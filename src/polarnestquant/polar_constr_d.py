"""Polar Lattice Construction-D Quantizer & Exact NSM Certificates (arXiv:2405.04051).

Exact integer and `Fraction` functions mirror `PolarNestQuant.PolarConstrD` and
`PolarNestQuant.QuantGoodness` bit-for-bit. Also implements a genuine 2-level
Polar Construction-D lattice quantizer over Z / 2Z / 4Z using Arikan Bhattacharyya
channel selection and Successive Cancellation List (SCL) quantization for
blocklengths N in {8, 16, 32, 64, 128, 256}.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np

G_ROGERS_UPPER = Fraction(5855, 100000)
G_E8_EXACT = Fraction(929, 12960)
G_D4_LOWER = Fraction(76603, 1000000)
G_D4_UPPER = Fraction(76604, 1000000)
G_D4_SQ_EXACT = Fraction(169, 28800)
G_D4_EXACT = float(13.0 * np.sqrt(2.0) / 240.0)
G_Z_EXACT = Fraction(1, 12)


def bit0(x: int) -> int:
    return int(x) % 2


def bit1(x: int) -> int:
    return (int(x) // 2) % 2


def constr_d_step(x: int, y: int) -> tuple[int, int, int]:
    """Return `(bit0(x+y), bit1(x+y), carry = bit0(x) & bit0(y))`."""
    s = int(x) + int(y)
    return bit0(s), bit1(s), bit0(x) * bit0(y)


def log2_det_constr_d(n: int, k0: int, k1: int) -> int:
    """Exact log2-determinant `2*N - (k0 + k1)` of 2-level Construction-D lattice."""
    return 2 * int(n) - (int(k0) + int(k1))


def arikan_bhattacharyya(z_num: int, z_den: int) -> dict[str, int | bool]:
    """Exact unreduced RatQ Arikan Bhattacharyya recursion matching Lean `zPlus` / `zMinusBound`."""
    # Exact unreduced RatQ arithmetic matching Lean ConstellationCore.RatQ
    zp_num = z_num * z_num
    zp_den = z_den * z_den
    # add z z -> (z_num * z_den + z_num * z_den, z_den * z_den)
    add_num = z_num * z_den + z_num * z_den
    add_den = z_den * z_den
    # sub (add z z) (mul z z)
    zm_num = add_num * zp_den - zp_num * add_den
    zm_den = add_den * zp_den
    z_f = Fraction(z_num, z_den)
    zp_f = z_f * z_f
    zm_f = 2 * z_f - zp_f
    return {
        "z_plus_num": zp_num,
        "z_plus_den": zp_den,
        "z_minus_num": zm_num,
        "z_minus_den": zm_den,
        "plus_strict_decay": zp_f < z_f,
        "minus_lt_one": zm_f < 1,
    }


def check_nsm_hierarchy() -> bool:
    """Exact Fraction verification of the strict NSM ordering certificate."""
    return (
        G_ROGERS_UPPER < G_E8_EXACT
        and G_E8_EXACT < G_D4_LOWER
        and G_D4_LOWER * G_D4_LOWER < G_D4_SQ_EXACT
        and G_D4_SQ_EXACT < G_D4_UPPER * G_D4_UPPER
        and G_D4_UPPER < G_Z_EXACT
    )


def check_polar_beats_e8(g_num: int, g_den: int) -> tuple[bool, bool]:
    """Return `(beats_e8, beats_z)` for rational NSM `g_num / g_den`."""
    gp = Fraction(g_num, g_den)
    return gp < G_E8_EXACT, gp < G_Z_EXACT


def arikan_bhattacharyya_profile(n: int, z0: float = 0.5) -> np.ndarray:
    """Compute exact Arikan Bhattacharyya parameters `Z(W_N^{(i)})` for blocklength `N = 2^m`."""
    z = np.array([float(z0)], dtype=np.float64)
    m = int(round(np.log2(n)))
    if (1 << m) != n:
        raise ValueError(f"Blocklength N must be a power of 2, got {n}")
    for _ in range(m):
        z_minus = np.minimum(1.0, 2.0 * z - z * z)
        z_plus = z * z
        nxt = np.empty(z.size * 2, dtype=np.float64)
        nxt[0::2] = z_minus
        nxt[1::2] = z_plus
        z = nxt
    return z


def polar_row_weights(n: int) -> np.ndarray:
    """Hamming weights of rows of the Arikan polar transform `G_N = [[1,0],[1,1]]^{\\otimes m}`."""
    if n <= 0 or (n & (n - 1)) != 0:
        raise ValueError(f"Blocklength N must be a power of 2, got {n}")
    return np.array([1 << bin(i).count("1") for i in range(n)], dtype=np.int32)


def select_polar_constr_d_sets(n: int) -> tuple[np.ndarray, np.ndarray]:
    """Select nested Construction-D Polar/RM information masks `(info0, info1)` of length `N = 2^m`.

    Constructs nested Reed-Muller / Polar codes `C_0 subseteq C_1` closed under Schur/carry
    product `C_0 * C_0 subseteq C_1` (for `m >= 3`):
      - `m = 3 (N = 8)`:  `C_0 = RM(0, 3)` (`k0 = 1`), `C_1 = RM(2, 3)` (`k1 = 7`) -> exact `2E_8`.
      - `m = 4 (N = 16)`: `C_0 = RM(1, 4)` (`k0 = 5`), `C_1 = RM(3, 4)` (`k1 = 15`) -> exact `BW_16`.
      - `m >= 5 (N = 32..256)`: degree-graded RM-Polar profile satisfying `2 * r0 <= r1` so
        `C_0 * C_0 subseteq C_1` holds algebraically.
    """
    m = int(round(np.log2(n)))
    if (1 << m) != n or m < 3:
        raise ValueError(f"Expected power-of-2 N >= 8, got {n}")
    # Row i of G_N has algebraic degree = m - popcount(i).
    # Product of two monomials of degree <= r0 has degree <= 2*r0.
    # Therefore choosing C_0 = {i : deg(i) <= r0} and C_1 = {i : deg(i) <= r1} with 2*r0 <= r1
    # GUARANTEES exact Construction-D carry closure C_0 * C_0 subseteq C_1!
    if m == 3:
        r0, r1 = 0, 2  # k0=1, k1=7 -> exact 2E_8!
    elif m == 4:
        r0, r1 = 1, 3  # k0=5, k1=15 -> exact BW_16!
    elif m == 5:
        r0, r1 = 1, 3  # k0=6, k1=26 -> BW_32-class!
    elif m == 6:
        r0, r1 = 1, 4  # k0=7, k1=57
    elif m == 7:
        r0, r1 = 2, 5  # k0=29, k1=120
    else:
        # m = 8 (N = 256) and larger: r0 = 2, r1 = 6 (2*2 = 4 <= 6 -> exact carry closure!)
        r0 = 2
        r1 = min(m - 1, max(2 * r0 + 1, m - 2))

    # Row i of Arikan G_N (with standard bit-reversal ordering) has weight 2^{popcount(i)}
    # and polynomial degree (m - popcount(i)).
    degs = np.array([m - bin(i).count("1") for i in range(n)], dtype=np.int32)
    info0 = degs <= r0
    info1 = degs <= r1
    return info0, info1


def polar_encode_bits(u: np.ndarray) -> np.ndarray:
    """In-place Arikan butterfly transform `u @ G_N (mod 2)` over last axis."""
    x = np.asarray(u, dtype=np.int64).copy()
    n = x.shape[-1]
    step = 1
    while step < n:
        x_view = x.reshape(*x.shape[:-1], n // (2 * step), 2, step)
        x_view[..., 0, :] ^= x_view[..., 1, :]
        step <<= 1
    return x & 1


def _binary_metric_to_2z(y: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """For real vector `y`, return `(cost_even, cost_odd)` squared distances to `2Z` and `2Z + 1`."""
    z_even = 2.0 * np.floor((y + 1.0) * 0.5)
    z_odd = 2.0 * np.floor(y * 0.5) + 1.0
    return (y - z_even) ** 2, (y - z_odd) ** 2


def polar_scl_quantize_level(
    y: np.ndarray,
    info_mask: np.ndarray,
    list_size: int = 16,
) -> np.ndarray:
    """Successive Cancellation List (SCL) binary polar quantizer minimizing squared distance.

    Given target `y` of shape `(N,)` and boolean `info_mask` (`True` = free information bit,
    `False` = frozen to 0), returns the lowest-squared-distance codeword `c in C subseteq {0,1}^N`
    to `y mod 2` using exact soft-metric Plotkin `(u + v, v)` tree recursion with list size `L`.
    """
    c0, c1 = _binary_metric_to_2z(y)
    # Signed LLR-like metric: delta = c1 - c0 (> 0 prefers bit 0, < 0 prefers bit 1).
    # In log-domain min-sum approximation for Euclidean squared distance:
    # We track active list of `(cost, u_bits_so_far)` and evaluate exact path metrics via SC LLR tree.
    # For fast, exact recursive SCL quantization:
    # Maintain list of states: each state has `(pm, u_bits)` where `u_bits` has length `n`.
    # Even cleaner & faster in pure NumPy: recursive Plotkin list quantizer `scl_node(c0, c1, mask, L)`
    # returning top-L pairs `(cost, codeword)` of length `len(c0)`!
    def _scl_rec(
        m0: np.ndarray,
        m1: np.ndarray,
        mask: np.ndarray,
        cap: int,
    ) -> tuple[np.ndarray, np.ndarray]:
        sz = m0.shape[0]
        if sz == 1:
            if bool(mask[0]):
                if m0[0] <= m1[0]:
                    return np.array([m0[0], m1[0]], dtype=np.float64), np.array([[0], [1]], dtype=np.int8)
                return np.array([m1[0], m0[0]], dtype=np.float64), np.array([[1], [0]], dtype=np.int8)
            return np.array([m0[0]], dtype=np.float64), np.array([[0]], dtype=np.int8)

        # Fast exact base cases: all-frozen (0 only), repetition (RM(0,k)),
        # single-parity-check (RM(k-1,k)), and all-free (rate 1).
        n_free = int(np.sum(mask))
        if n_free == 0:
            return np.array([float(np.sum(m0))], dtype=np.float64), np.zeros((1, sz), dtype=np.int8)
        if n_free == 1 and bool(mask[-1]):
            c_zero = float(np.sum(m0))
            c_one = float(np.sum(m1))
            if c_zero <= c_one:
                return (
                    np.array([c_zero, c_one], dtype=np.float64),
                    np.vstack([np.zeros((1, sz), dtype=np.int8), np.ones((1, sz), dtype=np.int8)]),
                )
            return (
                np.array([c_one, c_zero], dtype=np.float64),
                np.vstack([np.ones((1, sz), dtype=np.int8), np.zeros((1, sz), dtype=np.int8)]),
            )
        if n_free == sz - 1 and not bool(mask[0]):
            best_b = (m1 < m0).astype(np.int8)
            if int(np.sum(best_b)) % 2 != 0:
                flip = int(np.argmin(np.abs(m1 - m0)))
                best_b[flip] ^= 1
            best_cost = float(np.sum(np.where(best_b == 0, m0, m1)))
            return np.array([best_cost], dtype=np.float64), best_b[None, :]
        if n_free == sz:
            best_b = (m1 < m0).astype(np.int8)
            base_cost = float(np.sum(np.minimum(m0, m1)))
            return np.array([base_cost], dtype=np.float64), best_b[None, :]

        half = sz // 2
        # Arikan Plotkin decomposition: codeword c = (u ^ v, v) where u in C_left, v in C_right
        # Left branch (f-node / u): min over v in {0, 1} of m_left(u ^ v) + m_right(v)
        l0, l1 = m0[:half], m1[:half]
        r0, r1 = m0[half:], m1[half:]
        u0 = np.minimum(l0 + r0, l1 + r1)
        u1 = np.minimum(l1 + r0, l0 + r1)

        _, u_cands = _scl_rec(u0, u1, mask[:half], cap)
        # For each candidate u, solve right branch (g-node / v) with EXACT coupled metrics!
        all_costs: list[np.ndarray] = []
        all_codes: list[np.ndarray] = []
        for idx in range(u_cands.shape[0]):
            u_vec = u_cands[idx]
            # If u_i == 0: left bit == v_i; if u_i == 1: left bit == 1 - v_i
            v0 = np.where(u_vec == 0, l0, l1) + r0
            v1 = np.where(u_vec == 0, l1, l0) + r1
            vc, v_cands = _scl_rec(v0, v1, mask[half:], cap)
            # Combine (u ^ v, v)
            u_broad = np.broadcast_to(u_vec[None, :], v_cands.shape)
            combined = np.concatenate([u_broad ^ v_cands, v_cands], axis=1)
            all_costs.append(vc)
            all_codes.append(combined)

        cat_costs = np.concatenate(all_costs, axis=0)
        cat_codes = np.concatenate(all_codes, axis=0)
        if cat_costs.shape[0] > cap:
            order = np.argpartition(cat_costs, cap)[:cap]
            order = order[np.argsort(cat_costs[order])]
            return cat_costs[order], cat_codes[order]
        order = np.argsort(cat_costs)
        return cat_costs[order], cat_codes[order]

    # Single-parity-check fast exact Waggener/Conway-Sloane solver when only bit 0 is frozen
    if not bool(info_mask[0]) and bool(np.all(info_mask[1:])):
        best_b = (c1 < c0).astype(np.int8)
        if int(np.sum(best_b)) % 2 != 0:
            flip = int(np.argmin(np.abs(c1 - c0)))
            best_b[flip] ^= 1
        return best_b

    costs, codes = _scl_rec(c0, c1, info_mask, cap=max(1, int(list_size)))
    return codes[int(np.argmin(costs))]


def quantize_polar_constr_d_vector(
    y: np.ndarray,
    info0: np.ndarray,
    info1: np.ndarray,
    list_size: int = 16,
) -> np.ndarray:
    """Quantize `y in R^N` onto 2-level Polar Construction-D lattice `Lambda_D(C0, C1)`."""
    # Level 0: solve over C_0 (try top candidates or direct optimal for small C_0 like RM(0,3))
    c0_best = polar_scl_quantize_level(y, info0, list_size=list_size)
    # When k0 == 1 (repetition code {0^N, 1^N}), evaluate BOTH exact cosets like Conway-Sloane!
    if int(np.sum(info0)) == 1:
        cands_c0 = [np.zeros_like(c0_best), np.ones_like(c0_best)]
    else:
        cands_c0 = [c0_best]
        # Also test all-zero coset as safeguard when near origin
        if np.any(c0_best != 0):
            cands_c0.append(np.zeros_like(c0_best))

    best_x = None
    best_dist = np.inf
    for c0 in cands_c0:
        y1 = (y - c0.astype(np.float64)) * 0.5
        c1 = polar_scl_quantize_level(y1, info1, list_size=list_size)
        z = np.round((y1 - c1.astype(np.float64)) * 0.5)
        x = c0.astype(np.float64) + 2.0 * c1.astype(np.float64) + 4.0 * z
        dist = float(np.sum((y - x) ** 2))
        if dist < best_dist:
            best_dist = dist
            best_x = x
    assert best_x is not None
    return best_x


def empirical_polar_constr_d_nsm(
    n: int,
    n_samples: int = 256,
    seed: int = 0,
    list_size: int = 16,
) -> dict[str, float | int]:
    """Estimate empirical NSM `G(Lambda_D)` via exact modulo-4Z^N Voronoi dither sampling.

    Because `4*Z^N subseteq Lambda_D(C0, C1)`, sampling `u ~ Uniform([0, 4)^N)` yields
    quantization errors `e = u - Q(u)` whose empirical second moment normalized by
    `N * det(Lambda_D)^(2/N)` is an unbiased Monte Carlo estimator of `G(Lambda_D)`
    (with an exact upper bound for list decoding since any valid lattice point >= nearest point).
    """
    info0, info1 = select_polar_constr_d_sets(n)
    k0 = int(np.sum(info0))
    k1 = int(np.sum(info1))
    l2det = log2_det_constr_d(n, k0, k1)
    vol_pow = float(2.0 ** (2.0 * l2det / float(n)))

    rng = np.random.default_rng(seed)
    sq_errs = np.empty(n_samples, dtype=np.float64)
    for i in range(n_samples):
        u = rng.uniform(0.0, 4.0, size=n)
        x_hat = quantize_polar_constr_d_vector(u, info0, info1, list_size=list_size)
        sq_errs[i] = float(np.sum((u - x_hat) ** 2))
    mean_sq = float(np.mean(sq_errs))
    nsm = mean_sq / (float(n) * vol_pow)
    se = float(np.std(sq_errs, ddof=1) / np.sqrt(n_samples)) / (float(n) * vol_pow)
    return {
        "n_dim": int(n),
        "k0": k0,
        "k1": k1,
        "log2_det": l2det,
        "nsm": nsm,
        "se": se,
        "beats_z": bool(nsm < float(G_Z_EXACT)),
    }
