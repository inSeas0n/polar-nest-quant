"""NestQuant Appendix F Multi-Scale Beta-Union Codebook & Bellman Dynamic Programming.

Exact integer functions mirror `PolarNestQuant.QALDLQ` (Lean 4.37.0) bit-for-bit.
Continuous `fit_beta_scales_dp` computes optimal multi-scale grids via Bellman DP.
"""

from __future__ import annotations

import numpy as np


def beta_scale_cost(b: int, r: int, r_cov: int, ov_pen: int) -> int:
    """Exact integer scale cost `b^2 + (ov_pen if r > b * r_cov else 0)`."""
    return b * b + (ov_pen if r > b * r_cov else 0)


def beta_union_two_cost(b1: int, b2: int, r: int, r_cov: int, ov_pen: int) -> int:
    """Optimal two-scale beta-union cost."""
    c1 = beta_scale_cost(b1, r, r_cov, ov_pen)
    c2 = beta_scale_cost(b2, r, r_cov, ov_pen)
    return c1 if c1 <= c2 else c2


def sample_seg_cost(i: int, j: int) -> int:
    """Deterministic segment cost matching `EmitGoldenVectors.sampleSegCost`."""
    if j <= i:
        return 0
    d = j - i
    return d * d + 2 * d


def beta_dp(k: int, n: int) -> int:
    """Exact `(k + 1)`-segment Bellman DP minimum cost over `[0..n]` matching Lean `betaDP`."""
    dp = [sample_seg_cost(0, j) for j in range(n + 1)]
    for _ in range(k):
        nxt = [0] * (n + 1)
        for j in range(n + 1):
            best = dp[0] + sample_seg_cost(0, j)
            for m in range(1, j + 1):
                cand = dp[m] + sample_seg_cost(m, j)
                if cand < best:
                    best = cand
            nxt[j] = best
        dp = nxt
    return dp[n]


def fit_beta_scales_dp(
    blocks: np.ndarray,
    q: int,
    n_scales: int = 4,
    n_bins: int = 48,
) -> np.ndarray:
    """Fit `n_scales` optimal Voronoi codebook scales `beta_1 < ... < beta_K` via Bellman DP.

    Partitions the empirical 8D block norm distribution into `n_scales` contiguous segments,
    where each segment `[l, r]` assigns a covering scale `beta = r_max / r_cov_e8` (with `2E_8`
    inradius `r_in = q * sqrt(2) / 2` and covering radius `r_cov = q * 1.0`, so `beta = r_max / (0.85 * q)`
    avoids overload while minimizing granular MSE `~ beta^2 * G(E_8)`).
    """
    arr = np.asarray(blocks, dtype=np.float64)
    norms = np.linalg.norm(arr.reshape(-1, 8), axis=-1)
    norms = norms[norms > 0.0]
    if norms.size == 0:
        return np.array([1.0 / max(2, q)], dtype=np.float64)

    # Quantile-spaced histogram bins for exact O(K * B^2) Bellman DP
    qs = np.linspace(0.0, 1.0, n_bins + 1)
    edges = np.quantile(norms, qs)
    counts = np.zeros(n_bins, dtype=np.float64)
    bin_max = np.zeros(n_bins, dtype=np.float64)
    for bi in range(n_bins):
        lo, hi = edges[bi], edges[bi + 1]
        if bi < n_bins - 1:
            mask = (norms >= lo) & (norms < hi)
        else:
            mask = (norms >= lo) & (norms <= hi)
        counts[bi] = float(np.sum(mask))
        bin_max[bi] = float(np.max(norms[mask])) if np.any(mask) else float(hi)

    # Prefix sums of counts; 2E_8 inradius is sqrt(2) ~ 1.4142, so q * 2E_8 Voronoi cell
    # guarantees zero overload for all ||x|| <= q * sqrt(2). Using eff_r = 1.15 * q leaves
    # safe headroom for LDLQ error-feedback kicks and subtractive dither without wrap-around.
    eff_r = float(q) * 1.15
    pref_c = np.concatenate([[0.0], np.cumsum(counts)])

    seg_cost = np.full((n_bins + 1, n_bins + 1), np.inf, dtype=np.float64)
    seg_beta = np.zeros((n_bins + 1, n_bins + 1), dtype=np.float64)
    for i in range(n_bins + 1):
        seg_cost[i, i] = 0.0
        for j in range(i + 1, n_bins + 1):
            cnt = pref_c[j] - pref_c[i]
            rmax = float(np.max(bin_max[i:j]))
            tail_guard = 1.25 if j == n_bins else 1.0
            beta = max((rmax * tail_guard) / eff_r, 1e-6)
            seg_beta[i, j] = beta
            # Granular distortion proportional to cnt * beta^2
            seg_cost[i, j] = cnt * (beta * beta)

    k_eff = max(1, min(int(n_scales), n_bins))
    dp = np.full((k_eff + 1, n_bins + 1), np.inf, dtype=np.float64)
    parent = np.zeros((k_eff + 1, n_bins + 1), dtype=np.int32)
    dp[0, 0] = 0.0
    for k in range(1, k_eff + 1):
        for j in range(1, n_bins + 1):
            best_val = np.inf
            best_m = 0
            for m in range(k - 1, j):
                val = dp[k - 1, m] + seg_cost[m, j]
                if val < best_val:
                    best_val = val
                    best_m = m
            dp[k, j] = best_val
            parent[k, j] = best_m

    # Backtrack optimal partition
    scales: list[float] = []
    cur = n_bins
    for k in range(k_eff, 0, -1):
        prev = int(parent[k, cur])
        scales.append(float(seg_beta[prev, cur]))
        cur = prev
    scales.reverse()
    # Deduplicate while preserving strictly increasing order
    unique_scales = sorted({round(s, 9) for s in scales if s > 0.0})
    return np.array(unique_scales, dtype=np.float64)
