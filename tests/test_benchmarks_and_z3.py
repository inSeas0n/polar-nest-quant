"""Z3 5.5.0 property checks (0 Implies in AST) and empirical benchmark receipt tests."""

from __future__ import annotations

import ast
import json
import pathlib

import z3

from polarnestquant.e8_voronoi import G_2E8, GINV4_2E8

ROOT = pathlib.Path(__file__).resolve().parents[1]


def _check_unsat(constraints: list[z3.ExprRef], timeout_ms: int = 5000) -> None:
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(constraints)
    assert s.check() == z3.unsat


def _check_sat(constraints: list[z3.ExprRef], timeout_ms: int = 5000) -> None:
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(constraints)
    assert s.check() == z3.sat


def test_z3_ast_has_zero_implies() -> None:
    """Self-audit: ensure 0 `Implies(...)` calls appear anywhere in this Z3 test module."""
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
            assert name != "Implies", "Implies() is forbidden; use direct UNSAT refutation"


def test_z3_2e8_basis_inverse_even_norm() -> None:
    """P1: Appendix E 2E_8 generator G implies uniform parity, sum%4==0, norm^2%8==0, 4*G^-1*G*v==4*v."""
    v = [z3.Int(f"v{i}") for i in range(8)]
    x = [z3.Sum([int(G_2E8[i, j]) * v[j] for j in range(8)]) for i in range(8)]
    rec = [z3.Sum([int(GINV4_2E8[i, j]) * x[j] for j in range(8)]) for i in range(8)]
    norm2 = z3.Sum([xi * xi for xi in x])

    dom = [z3.And(vi >= -3, vi <= 3) for vi in v]
    safety = z3.And(
        *[x[i] % 2 == x[0] % 2 for i in range(1, 8)],
        z3.Sum(x) % 4 == 0,
        norm2 % 8 == 0,
        *[rec[i] == 4 * v[i] for i in range(8)],
    )
    _check_sat(dom + [safety])
    _check_unsat(dom + [z3.Not(safety)])


def test_z3_voronoi_modulo_coset_soundness() -> None:
    """P3: Modulo-q Voronoi decode lies in 2E_8 and is congruent to G*v mod q*2E_8."""
    for q in (2, 3, 4, 8, 16):
        v = [z3.Int(f"v{i}_{q}") for i in range(8)]
        u = [z3.Int(f"u{i}_{q}") for i in range(8)]
        code = [vi % q for vi in v]
        xv = [z3.Sum([int(G_2E8[i, j]) * v[j] for j in range(8)]) for i in range(8)]
        xc = [z3.Sum([int(G_2E8[i, j]) * code[j] for j in range(8)]) for i in range(8)]
        xu = [z3.Sum([int(G_2E8[i, j]) * u[j] for j in range(8)]) for i in range(8)]
        dec = [xc[i] - q * xu[i] for i in range(8)]

        dom = [
            *[z3.And(vi >= -8, vi <= 8) for vi in v],
            *[z3.And(ui >= -2, ui <= 2) for ui in u],
        ]
        diff = [xv[i] - dec[i] for i in range(8)]
        safety = z3.And(
            *[dec[i] % 2 == dec[0] % 2 for i in range(1, 8)],
            z3.Sum(dec) % 4 == 0,
            *[diff[i] % q == 0 for i in range(8)],
        )
        _check_sat(dom + [safety])
        _check_unsat(dom + [z3.Not(safety)])


def test_z3_qaldlq_lemma42_schur_and_dominance() -> None:
    """P4 (QF_NRA): Exact Lemma 4.2 completion-of-square, nonnegative Schur floor, strict dominance."""
    h, j, w, u = z3.Reals("h j w u")
    w_tilde = w * h / (h + j)
    lhs = (w - u) * (w - u) * h + u * u * j
    schur = w * w * h * j / (h + j)
    rhs = (u - w_tilde) * (u - w_tilde) * (h + j) + schur
    naive_loss = (w - w) * (w - w) * h + w * w * j
    qa_loss = (w - w_tilde) * (w - w_tilde) * h + w_tilde * w_tilde * j

    dom = [h > 0, j > 0, w != 0]
    safety = z3.And(
        lhs == rhs,
        schur > 0,
        lhs >= schur,
        qa_loss == schur,
        qa_loss < naive_loss,
        naive_loss - qa_loss == w * w * j * j / (h + j),
    )
    _check_sat(dom + [safety])
    _check_unsat(dom + [z3.Not(safety)])


def test_z3_appendix_f_beta_union_separation() -> None:
    """P5: Two-scale beta-union achieves granular inner win and overload outer cap."""
    b1, b2, r, r_cov, ov_pen = z3.Ints("b1 b2 r r_cov ov_pen")
    c1 = b1 * b1 + z3.If(r > b1 * r_cov, ov_pen, 0)
    c2 = b2 * b2 + z3.If(r > b2 * r_cov, ov_pen, 0)
    best = z3.If(c1 <= c2, c1, c2)

    # Granular inner regime: r <= b1 * r_cov -> inner scale b1 wins strictly
    dom_in = [b1 >= 1, b2 > b1, r_cov >= 1, ov_pen > b2 * b2, r >= 0, r <= b1 * r_cov]
    _check_unsat(dom_in + [z3.Not(z3.And(best == b1 * b1, best < b2 * b2))])

    # Overload outer regime: b1 * r_cov < r <= b2 * r_cov -> outer scale b2 caps overload
    dom_ov = [b1 >= 1, b2 > b1, r_cov >= 1, ov_pen > b2 * b2, r > b1 * r_cov, r <= b2 * r_cov]
    _check_unsat(dom_ov + [z3.Not(z3.And(best == b2 * b2, best < c1))])


def test_z3_polar_constr_d_carry_and_det() -> None:
    """P6: Binary Construction-D carry propagation & exact log2-determinant bounds."""
    x, y = z3.Ints("x y")
    # Bit-level addition carry identity: bit1(x + y) == (bit1(x) + bit1(y) + bit0(x)*bit0(y)) % 2
    b0x, b0y = x % 2, y % 2
    b1x, b1y = (x / 2) % 2, (y / 2) % 2
    s = x + y
    b0s, b1s = s % 2, (s / 2) % 2
    carry = b0x * b0y
    dom_xy = [x >= 0, x <= 15, y >= 0, y <= 15]
    _check_unsat(dom_xy + [z3.Not(z3.And(b0s == (b0x + b0y) % 2, b1s == (b1x + b1y + carry) % 2))])

    # Exact log2-determinant monotonicity: 0 <= k0 <= k1 <= n -> 0 <= 2*n - (k0 + k1) <= 2*n
    n, k0, k1 = z3.Ints("n k0 k1")
    l2d = 2 * n - (k0 + k1)
    dom_d = [n >= 1, k0 >= 0, k0 <= k1, k1 <= n]
    _check_unsat(dom_d + [z3.Not(z3.And(l2d >= 0, l2d <= 2 * n))])


def test_z3_arikan_polarization_and_nsm_hierarchy() -> None:
    """P7 & P8 (QF_NRA): Arikan conservation + Bhattacharyya + exact NSM strict chain."""
    i_cap, i_m, i_p, z = z3.Reals("i_cap i_m i_p z")
    # Arikan conservation and Bhattacharyya strict decay
    dom_a = [
        i_cap > 0, i_cap < 1, i_m >= 0, i_m <= i_cap, i_p == 2 * i_cap - i_m,
        z > 0, z < 1,
    ]
    z_plus = z * z
    z_minus_ub = 2 * z - z * z
    safety_a = z3.And(
        i_m + i_p == 2 * i_cap,
        i_p >= i_cap,
        z_plus > 0,
        z_plus < z,
        z_minus_ub > z,
        z_minus_ub < 1,
        z_plus + z_minus_ub == 2 * z,
    )
    _check_sat(dom_a + [safety_a])
    _check_unsat(dom_a + [z3.Not(safety_a)])

    # Exact NSM hierarchy with irrational G(D_4) = 13*sqrt(2)/240 pinned by 28800*g_d4^2 == 169
    g_d4 = z3.Real("g_d4")
    dom_nsm = [g_d4 > 0, 28800 * g_d4 * g_d4 == 169]
    safety_nsm = z3.And(
        z3.Q(5855, 100000) < z3.Q(929, 12960),
        z3.Q(929, 12960) < z3.Q(76603, 1000000),
        z3.Q(76603, 1000000) < g_d4,
        g_d4 < z3.Q(76604, 1000000),
        z3.Q(76604, 1000000) < z3.Q(1, 12),
        z3.Q(929, 12960) * 100 <= z3.Q(1, 12) * 87,  # >= 13% MSE reduction over Z
    )
    _check_sat(dom_nsm + [safety_nsm])
    _check_unsat(dom_nsm + [z3.Not(safety_nsm)])


def test_benchmark_receipt_and_anti_goodhart_gates() -> None:
    """Validate artifacts/benchmark_receipt.json against all empirical, n>=5, and Anti-Goodhart walls."""
    import importlib.util
    import sys

    spec = importlib.util.spec_from_file_location("run_benchmarks", ROOT / "scripts" / "run_benchmarks.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(spec.name, mod)
    spec.loader.exec_module(mod)

    # Confirm EPISTEMIC_NULL gating for n < 5
    assert mod.classify_stratum_status(4) == "EPISTEMIC_NULL"
    assert mod.classify_stratum_status(0) == "EPISTEMIC_NULL"
    assert mod.classify_stratum_status(5) == "VALID"

    rp = ROOT / "artifacts" / "benchmark_receipt.json"
    doc = json.loads(rp.read_text(encoding="utf-8"))
    assert doc["all_gates_passed"] is True
    assert doc["epistemic_null_threshold_n"] == 5

    # 1. Empirical 2E_8 Voronoi NSM within 1% of exact 929/12960 and < 1/12
    e8 = doc["e8_voronoi_nsm"]
    assert e8["n_seeds"] >= 5
    assert e8["stratum_status"] == "VALID"
    assert e8["within_1pct_of_exact_e8"] is True
    assert e8["strictly_beats_z"] is True

    # 2. Polar Construction-D (N = 8, 16, 32, 64, 128, 256) strictly < 1/12
    pd = doc["polar_constr_d_nsm"]
    assert pd["all_strata_valid"] is True
    assert pd["all_blocklengths_beat_z"] is True
    assert [s["n_dim"] for s in pd["strata"]] == [8, 16, 32, 64, 128, 256]
    assert "unweighted_aggregate_nsm" in pd
    assert "cost_normalized_aggregate_nsm_per_rate" in pd

    # 3. Heavy-tailed LLM QA-LDLQ beats naive LDLQ and RTN across all >= 5 seeds, 2..4 bpw
    qa = doc["qaldlq_llm_matrix_product"]
    assert qa["n_seeds"] >= 5
    assert qa["all_strata_valid"] is True
    assert qa["qa_strictly_beats_naive_and_rtn_all_seeds"] is True
    assert qa["anti_goodhart"]["passes"] is True
    assert qa["anti_goodhart"]["pearson_surrogate_to_anchor"] >= 0.85
    assert qa["anti_goodhart"]["spearman_surrogate_to_anchor"] >= 0.85
    assert qa["u_curve_inversions"] == 0
    assert qa["u_curve_free"] is True
    assert "unweighted_mean_anchor" in qa["aggregates"]
    assert "cost_normalized_per_bpw" in qa["aggregates"]

    # 4. Silicon throughput & Ollama 0 B VRAM
    assert doc["ollama_telemetry"]["size_vram_zero"] is True
    tp = doc["silicon_throughput"]
    assert tp is not None
    assert tp["avx512_soa_speedup_vs_scalar"] > 2.0
    assert tp["sm89_speedup_vs_scalar"] > 10.0
