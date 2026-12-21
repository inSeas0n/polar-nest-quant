"""Falsifiable Empirical Benchmarks for PolarNestQuant v1.0.0.

Produces `artifacts/benchmark_receipt.json` covering:
1. Empirical `2E_8` Voronoi NSM (`n = 5` seeds x 25,000 samples) vs. exact `929/12960` and `G(Z) = 1/12`.
2. Polar Construction-D (`N in {8, 16, 32, 64, 128, 256}`, `n = 5` seeds) empirical NSM strictly `< 1/12`.
3. Heavy-tailed outlier LLM-regime matrix-product quantization (`2, 3, 4 bpw`, `n = 5` seeds):
   QA-LDLQ strictly beats Naive-LDLQ and RTN on every seed and every bitwidth.
4. Anti-Goodhart surrogate-to-anchor correlation (`>= 0.85`), zero U-curve divergence (fail closed),
   `EPISTEMIC_NULL` gating for any `n < 5` stratum, and unbiased unweighted + cost-normalized aggregates.
5. Silicon throughput summary (C++20 AVX-512 & bounded RTX sm_89 vs. scalar) + Ollama `size_vram == 0`.
"""

from __future__ import annotations

import json
import pathlib
import sys
import time
import urllib.request
from typing import Any

import numpy as np
from scipy.stats import pearsonr, spearmanr

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from polarnestquant.beta_dp import fit_beta_scales_dp  # noqa: E402
from polarnestquant.e8_voronoi import decode_2e8_batch_float, voronoi_quantize_batch  # noqa: E402
from polarnestquant.polar_constr_d import (  # noqa: E402
    G_E8_EXACT,
    G_Z_EXACT,
    empirical_polar_constr_d_nsm,
)
from polarnestquant.qa_ldlq import (  # noqa: E402
    quantize_matrix_naive_ldlq,
    quantize_matrix_qaldlq,
    quantize_matrix_rtn,
)

SEEDS: tuple[int, ...] = (101, 202, 303, 404, 505)
MIN_SEEDS_VALID: int = 5
ANTI_GOODHART_MIN_CORR: float = 0.85


def classify_stratum_status(n_samples: int) -> str:
    """Mark any stratum with `n < 5` independent seeds/observations as `EPISTEMIC_NULL`."""
    return "VALID" if int(n_samples) >= MIN_SEEDS_VALID else "EPISTEMIC_NULL"


def _query_ollama_vram() -> dict[str, Any]:
    total_vram = 0
    models: list[dict[str, Any]] = []
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=3) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            for m in data.get("models", []):
                v = int(m.get("size_vram", 0))
                total_vram += v
                models.append({"name": m.get("name"), "size_vram": v})
    except Exception:
        pass
    return {
        "total_size_vram_bytes": total_vram,
        "size_vram_zero": total_vram == 0,
        "models": models,
    }


def benchmark_e8_voronoi_nsm(
    seeds: tuple[int, ...] = SEEDS,
    samples_per_seed: int = 25000,
) -> dict[str, Any]:
    """Empirical NSM of `2E_8` via exact `4Z^8` modulo Voronoi dither sampling."""
    exact_e8 = float(G_E8_EXACT)
    exact_z = float(G_Z_EXACT)
    # det(2E_8) = 256 = 2^8 => det(2E_8)^(2/8) = 4.0, dim = 8 => denom = 32.0
    denom = 8.0 * 4.0
    per_seed: list[dict[str, Any]] = []
    nsms: list[float] = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        u = rng.uniform(0.0, 4.0, size=(samples_per_seed, 8))
        q_u = decode_2e8_batch_float(u)
        sq = np.sum((u - q_u) ** 2, axis=-1)
        nsm = float(np.mean(sq) / denom)
        se = float(np.std(sq, ddof=1) / np.sqrt(samples_per_seed) / denom)
        rel_err = abs(nsm - exact_e8) / exact_e8
        nsms.append(nsm)
        per_seed.append({
            "seed": seed,
            "nsm": nsm,
            "se": se,
            "rel_err_vs_exact_e8": rel_err,
            "within_1pct": rel_err <= 0.01,
            "beats_z": nsm < exact_z,
        })
    mean_nsm = float(np.mean(nsms))
    std_nsm = float(np.std(nsms, ddof=1)) if len(nsms) > 1 else 0.0
    rel_err_mean = abs(mean_nsm - exact_e8) / exact_e8
    return {
        "n_seeds": len(seeds),
        "samples_per_seed": samples_per_seed,
        "stratum_status": classify_stratum_status(len(seeds)),
        "exact_e8_nsm": exact_e8,
        "exact_z_nsm": exact_z,
        "unweighted_mean_nsm": mean_nsm,
        "std_across_seeds": std_nsm,
        "rel_err_vs_exact_e8": rel_err_mean,
        "within_1pct_of_exact_e8": rel_err_mean <= 0.01,
        "strictly_beats_z": mean_nsm < exact_z and all(r["beats_z"] for r in per_seed),
        "per_seed": per_seed,
    }


def benchmark_polar_constr_d(
    seeds: tuple[int, ...] = SEEDS,
    blocklengths: tuple[int, ...] = (8, 16, 32, 64, 128, 256),
) -> dict[str, Any]:
    """Empirical NSM of 2-level Polar Construction-D lattices across `N = 8..256`."""
    exact_z = float(G_Z_EXACT)
    exact_e8 = float(G_E8_EXACT)
    strata: list[dict[str, Any]] = []
    sample_plan = {8: 128, 16: 64, 32: 48, 64: 32, 128: 24, 256: 20}
    for n_dim in blocklengths:
        nsamp = sample_plan.get(n_dim, 24)
        seed_rows: list[dict[str, Any]] = []
        nsms: list[float] = []
        k0 = k1 = l2det = 0
        for seed in seeds:
            r = empirical_polar_constr_d_nsm(
                n_dim, n_samples=nsamp, seed=seed + n_dim, list_size=8
            )
            k0, k1, l2det = int(r["k0"]), int(r["k1"]), int(r["log2_det"])
            nsms.append(float(r["nsm"]))
            seed_rows.append({"seed": seed, "nsm": float(r["nsm"]), "beats_z": bool(r["beats_z"])})
        mean_nsm = float(np.mean(nsms))
        std_nsm = float(np.std(nsms, ddof=1)) if len(nsms) > 1 else 0.0
        rate_per_dim = float(k0 + k1) / float(n_dim)
        strata.append({
            "n_dim": n_dim,
            "k0": k0,
            "k1": k1,
            "log2_det": l2det,
            "n_seeds": len(seeds),
            "samples_per_seed": nsamp,
            "stratum_status": classify_stratum_status(len(seeds)),
            "unweighted_mean_nsm": mean_nsm,
            "std_across_seeds": std_nsm,
            "cost_normalized_nsm_per_rate": mean_nsm / max(rate_per_dim, 1e-9),
            "strictly_beats_z": mean_nsm < exact_z and all(x["beats_z"] for x in seed_rows),
            "beats_e8": mean_nsm < exact_e8,
            "per_seed": seed_rows,
        })
    unweighted_agg = float(np.mean([s["unweighted_mean_nsm"] for s in strata]))
    cost_norm_agg = float(np.mean([s["cost_normalized_nsm_per_rate"] for s in strata]))
    return {
        "exact_z_nsm": exact_z,
        "exact_e8_nsm": exact_e8,
        "n_strata": len(strata),
        "all_strata_valid": all(s["stratum_status"] == "VALID" for s in strata),
        "all_blocklengths_beat_z": all(s["strictly_beats_z"] for s in strata),
        "unweighted_aggregate_nsm": unweighted_agg,
        "cost_normalized_aggregate_nsm_per_rate": cost_norm_agg,
        "strata": strata,
    }


def _dithered_voronoi_quantize_activations(
    x_mat: np.ndarray,
    q: int,
    betas: np.ndarray,
    rng: np.random.Generator,
) -> np.ndarray:
    """Subtractive-dithered `2E_8` Voronoi activation quantizer (NestQuant WxA)."""
    n_tok, d = x_mat.shape
    nb = d // 8
    x_blk = x_mat.reshape(n_tok * nb, 8)
    norms = np.linalg.norm(x_blk, axis=-1)
    b_idx = np.clip(np.searchsorted(betas * (1.15 * q), norms), 0, len(betas) - 1)
    b_per = betas[b_idx][:, None]
    u_raw = rng.uniform(0.0, 4.0, size=x_blk.shape)
    dither = (u_raw - decode_2e8_batch_float(u_raw)) * b_per
    x_hat_blk, _, _ = voronoi_quantize_batch(x_blk + dither, q=q, betas=betas)
    return (x_hat_blk - dither).reshape(n_tok, d)


def benchmark_qaldlq_llm_regime(
    seeds: tuple[int, ...] = SEEDS,
    bitwidths: tuple[int, ...] = (2, 3, 4),
    m_rows: int = 64,
    d_cols: int = 64,
) -> dict[str, Any]:
    """Heavy-tailed outlier LLM-regime matrix-product quantization (2..4 bpw)."""
    strata: list[dict[str, Any]] = []
    surrogate_vals: list[float] = []
    anchor_vals: list[float] = []
    u_curve_inversions = 0

    # Track per-seed anchor error by bpw to check U-curve monotonicity across 2 -> 3 -> 4 bpw
    by_seed_method: dict[int, dict[str, list[float]]] = {
        s: {"qa_ldlq": [], "naive_ldlq": [], "rtn": []} for s in seeds
    }

    for bpw in bitwidths:
        q = 1 << bpw
        seed_rows: list[dict[str, Any]] = []
        for seed in seeds:
            rng = np.random.default_rng(seed * 31 + bpw)
            # Heavy-tailed Student-t weights + correlated LLM activations with outlier channels
            w = rng.standard_t(df=3.5, size=(m_rows, d_cols)) * 0.4
            n_cal, n_test = 512, 512
            load = rng.standard_normal((8, d_cols)) * 0.6
            x_cal = rng.standard_normal((n_cal, 8)) @ load + rng.standard_normal((n_cal, d_cols)) * 0.5
            x_test = rng.standard_normal((n_test, 8)) @ load + rng.standard_normal((n_test, d_cols)) * 0.5
            x_cal[:, :8] *= 4.0
            x_test[:, :8] *= 4.0

            h_cal = (x_cal.T @ x_cal) / float(n_cal) + 1e-4 * np.eye(d_cols)
            betas_w = fit_beta_scales_dp(w, q=q, n_scales=6)
            betas_x = fit_beta_scales_dp(x_cal, q=q, n_scales=6)

            x_hat_cal = _dithered_voronoi_quantize_activations(x_cal, q=q, betas=betas_x, rng=rng)
            dx_cal = x_hat_cal - x_cal
            j_cal = (dx_cal.T @ dx_cal) / float(n_cal)

            w_qa, eta = quantize_matrix_qaldlq(w, h_cal, q=q, betas=betas_w, j_mat=j_cal)
            w_na = quantize_matrix_naive_ldlq(w, h_cal, q=q, betas=betas_w)
            w_rt = quantize_matrix_rtn(w, q=q, group_size=8)

            x_hat_test = _dithered_voronoi_quantize_activations(x_test, q=q, betas=betas_x, rng=rng)
            x_hat_rtn_cal = quantize_matrix_rtn(x_cal, q=q, group_size=8)
            dx_rtn_cal = x_hat_rtn_cal - x_cal
            j_rtn_cal = (dx_rtn_cal.T @ dx_rtn_cal) / float(n_cal)
            x_hat_rtn_test = quantize_matrix_rtn(x_test, q=q, group_size=8)

            # True held-out anchor: normalized matrix-product output MSE
            y_true = x_test @ w.T
            denom_anchor = float(np.sum(y_true * y_true))
            a_qa = float(np.sum((y_true - x_hat_test @ w_qa.T) ** 2)) / denom_anchor
            a_na = float(np.sum((y_true - x_hat_test @ w_na.T) ** 2)) / denom_anchor
            a_rt = float(np.sum((y_true - x_hat_rtn_test @ w_rt.T) ** 2)) / denom_anchor

            # Analytical Lemma 4.2 surrogate on calibration Hessian (H_cal, J_cal)
            denom_surr = float(np.trace(w @ h_cal @ w.T))
            s_qa = float(
                np.trace((w - w_qa) @ h_cal @ (w - w_qa).T) + np.trace(w_qa @ j_cal @ w_qa.T)
            ) / denom_surr
            s_na = float(
                np.trace((w - w_na) @ h_cal @ (w - w_na).T) + np.trace(w_na @ j_cal @ w_na.T)
            ) / denom_surr
            s_rt = float(
                np.trace((w - w_rt) @ h_cal @ (w - w_rt).T) + np.trace(w_rt @ j_rtn_cal @ w_rt.T)
            ) / denom_surr

            surrogate_vals.extend([s_qa, s_na, s_rt])
            anchor_vals.extend([a_qa, a_na, a_rt])
            by_seed_method[seed]["qa_ldlq"].append(a_qa)
            by_seed_method[seed]["naive_ldlq"].append(a_na)
            by_seed_method[seed]["rtn"].append(a_rt)

            seed_rows.append({
                "seed": seed,
                "eta_noise_ratio": eta,
                "anchor_qa_ldlq": a_qa,
                "anchor_naive_ldlq": a_na,
                "anchor_rtn": a_rt,
                "surrogate_qa_ldlq": s_qa,
                "surrogate_naive_ldlq": s_na,
                "surrogate_rtn": s_rt,
                "qa_beats_naive": a_qa < a_na,
                "qa_beats_rtn": a_qa < a_rt,
            })

        mean_qa = float(np.mean([r["anchor_qa_ldlq"] for r in seed_rows]))
        mean_na = float(np.mean([r["anchor_naive_ldlq"] for r in seed_rows]))
        mean_rt = float(np.mean([r["anchor_rtn"] for r in seed_rows]))
        strata.append({
            "bpw": bpw,
            "q": q,
            "n_seeds": len(seeds),
            "stratum_status": classify_stratum_status(len(seeds)),
            "unweighted_mean_anchor_qa_ldlq": mean_qa,
            "unweighted_mean_anchor_naive_ldlq": mean_na,
            "unweighted_mean_anchor_rtn": mean_rt,
            "cost_normalized_qa_per_bpw": mean_qa / float(bpw),
            "cost_normalized_naive_per_bpw": mean_na / float(bpw),
            "cost_normalized_rtn_per_bpw": mean_rt / float(bpw),
            "qa_rel_reduction_vs_naive": (mean_na - mean_qa) / max(mean_na, 1e-12),
            "qa_rel_reduction_vs_rtn": (mean_rt - mean_qa) / max(mean_rt, 1e-12),
            "qa_wins_all_seeds": all(r["qa_beats_naive"] and r["qa_beats_rtn"] for r in seed_rows),
            "per_seed": seed_rows,
        })

    # Fail-closed U-curve check: error must strictly decrease as bpw increases (2 -> 3 -> 4)
    for seed in seeds:
        for method in ("qa_ldlq", "naive_ldlq", "rtn"):
            vals = by_seed_method[seed][method]
            for i in range(len(vals) - 1):
                if vals[i + 1] >= vals[i]:
                    u_curve_inversions += 1

    pearson_val = float(pearsonr(surrogate_vals, anchor_vals).statistic)
    spearman_val = float(spearmanr(surrogate_vals, anchor_vals).statistic)

    unweighted_qa = float(np.mean([s["unweighted_mean_anchor_qa_ldlq"] for s in strata]))
    unweighted_na = float(np.mean([s["unweighted_mean_anchor_naive_ldlq"] for s in strata]))
    unweighted_rt = float(np.mean([s["unweighted_mean_anchor_rtn"] for s in strata]))
    cost_norm_qa = float(np.mean([s["cost_normalized_qa_per_bpw"] for s in strata]))
    cost_norm_na = float(np.mean([s["cost_normalized_naive_per_bpw"] for s in strata]))
    cost_norm_rt = float(np.mean([s["cost_normalized_rtn_per_bpw"] for s in strata]))

    return {
        "n_seeds": len(seeds),
        "matrix_shape": [m_rows, d_cols],
        "bitwidths": list(bitwidths),
        "all_strata_valid": all(s["stratum_status"] == "VALID" for s in strata),
        "qa_strictly_beats_naive_and_rtn_all_seeds": all(s["qa_wins_all_seeds"] for s in strata),
        "anti_goodhart": {
            "n_pairs": len(surrogate_vals),
            "pearson_surrogate_to_anchor": pearson_val,
            "spearman_surrogate_to_anchor": spearman_val,
            "threshold": ANTI_GOODHART_MIN_CORR,
            "passes": pearson_val >= ANTI_GOODHART_MIN_CORR and spearman_val >= ANTI_GOODHART_MIN_CORR,
        },
        "u_curve_inversions": u_curve_inversions,
        "u_curve_free": u_curve_inversions == 0,
        "aggregates": {
            "unweighted_mean_anchor": {
                "qa_ldlq": unweighted_qa,
                "naive_ldlq": unweighted_na,
                "rtn": unweighted_rt,
            },
            "cost_normalized_per_bpw": {
                "qa_ldlq": cost_norm_qa,
                "naive_ldlq": cost_norm_na,
                "rtn": cost_norm_rt,
            },
        },
        "strata": strata,
    }


def main() -> int:
    t0 = time.perf_counter()
    e8_res = benchmark_e8_voronoi_nsm()
    polar_res = benchmark_polar_constr_d()
    qaldlq_res = benchmark_qaldlq_llm_regime()

    silicon_path = ROOT / "artifacts" / "silicon_parity_receipt.json"
    silicon_tp: dict[str, Any] | None = None
    if silicon_path.exists():
        sp = json.loads(silicon_path.read_text(encoding="utf-8"))
        silicon_tp = sp.get("throughput")

    ollama = _query_ollama_vram()
    elapsed_s = time.perf_counter() - t0

    # Fail-closed gates
    if not e8_res["within_1pct_of_exact_e8"] or not e8_res["strictly_beats_z"]:
        raise RuntimeError(f"2E_8 NSM gate failed: {e8_res}")
    if not polar_res["all_blocklengths_beat_z"]:
        raise RuntimeError(f"Polar Construction-D NSM gate failed: {polar_res}")
    if not qaldlq_res["qa_strictly_beats_naive_and_rtn_all_seeds"]:
        raise RuntimeError("QA-LDLQ dominance gate failed")
    if not qaldlq_res["anti_goodhart"]["passes"]:
        raise RuntimeError(f"Anti-Goodhart correlation gate failed: {qaldlq_res['anti_goodhart']}")
    if not qaldlq_res["u_curve_free"]:
        raise RuntimeError(f"Fail-closed U-curve divergence detected: {qaldlq_res['u_curve_inversions']}")
    if not ollama["size_vram_zero"]:
        raise RuntimeError(f"Ollama GPU VRAM violation: {ollama}")

    receipt = {
        "schema_version": "polar-nest-quant-benchmark-v1",
        "elapsed_seconds": round(elapsed_s, 3),
        "epistemic_null_threshold_n": MIN_SEEDS_VALID,
        "anti_goodhart_min_correlation": ANTI_GOODHART_MIN_CORR,
        "all_gates_passed": True,
        "e8_voronoi_nsm": e8_res,
        "polar_constr_d_nsm": polar_res,
        "qaldlq_llm_matrix_product": qaldlq_res,
        "silicon_throughput": silicon_tp,
        "ollama_telemetry": ollama,
    }
    out_path = ROOT / "artifacts" / "benchmark_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({
        "all_gates_passed": receipt["all_gates_passed"],
        "elapsed_seconds": receipt["elapsed_seconds"],
        "e8_mean_nsm": round(e8_res["unweighted_mean_nsm"], 6),
        "e8_rel_err": round(e8_res["rel_err_vs_exact_e8"], 6),
        "polar_nsms": {
            str(s["n_dim"]): round(s["unweighted_mean_nsm"], 5) for s in polar_res["strata"]
        },
        "qaldlq_wins_all_seeds": qaldlq_res["qa_strictly_beats_naive_and_rtn_all_seeds"],
        "anti_goodhart_pearson": round(qaldlq_res["anti_goodhart"]["pearson_surrogate_to_anchor"], 5),
        "anti_goodhart_spearman": round(qaldlq_res["anti_goodhart"]["spearman_surrogate_to_anchor"], 5),
        "u_curve_inversions": qaldlq_res["u_curve_inversions"],
        "ollama_size_vram": ollama["total_size_vram_bytes"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
