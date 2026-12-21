"""NestQuant Appendix E 2E_8 Basis, Conway-Sloane Decoder & Definition 4.1 Voronoi Modulo Codes.

Exact integer operations mirror `PolarNestQuant.E8Voronoi` (Lean 4.37.0) bit-for-bit.
Vectorized float64/float32 paths support high-throughput NSM estimation and LLM quantization.
"""

from __future__ import annotations

from typing import Sequence

import numpy as np

G_2E8: np.ndarray = np.array(
    [
        [1, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 2, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 2, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 2, 0],
        [1, 4, 2, 2, 2, 2, 2, 2],
        [1, 0, 0, 2, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 2, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 2],
    ],
    dtype=np.int64,
)

GINV4_2E8: np.ndarray = np.array(
    [
        [4, 0, 0, 0, 0, 0, 0, 0],
        [5, -1, -1, -1, 1, -1, -1, -1],
        [-2, 2, 0, 0, 0, 0, 0, 0],
        [-2, 0, 0, 0, 0, 2, 0, 0],
        [-2, 0, 2, 0, 0, 0, 0, 0],
        [-2, 0, 0, 0, 0, 0, 2, 0],
        [-2, 0, 0, 2, 0, 0, 0, 0],
        [-2, 0, 0, 0, 0, 0, 0, 2],
    ],
    dtype=np.int64,
)


def mul_g(v: Sequence[int]) -> list[int]:
    """Exact integer matrix-vector product `G * v` for NestQuant Appendix E `2E_8` basis."""
    v0, v1, v2, v3, v4, v5, v6, v7 = (int(t) for t in v)
    return [
        v0,
        v0 + 2 * v2,
        v0 + 2 * v4,
        v0 + 2 * v6,
        v0 + 4 * v1 + 2 * v2 + 2 * v3 + 2 * v4 + 2 * v5 + 2 * v6 + 2 * v7,
        v0 + 2 * v3,
        v0 + 2 * v5,
        v0 + 2 * v7,
    ]


def mul_ginv4(x: Sequence[int]) -> list[int]:
    """Exact integer scaled inverse `(4 * G^{-1}) * x`."""
    x0, x1, x2, x3, x4, x5, x6, x7 = (int(t) for t in x)
    return [
        4 * x0,
        5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7,
        2 * x1 - 2 * x0,
        2 * x5 - 2 * x0,
        2 * x2 - 2 * x0,
        2 * x6 - 2 * x0,
        2 * x3 - 2 * x0,
        2 * x7 - 2 * x0,
    ]


def inv_g(x: Sequence[int]) -> list[int]:
    """Exact integer basis coordinates `G^{-1} * x` for `x in 2E_8`."""
    return [c // 4 for c in mul_ginv4(x)]


def is_2e8(x: Sequence[int]) -> bool:
    """Exact `2E_8` membership predicate: uniform parity and coordinate sum == 0 (mod 4)."""
    xs = [int(t) for t in x]
    p = xs[0] % 2
    return all(c % 2 == p for c in xs[1:]) and (sum(xs) % 4 == 0)


def norm_sq8(x: Sequence[int]) -> int:
    return sum(int(c) * int(c) for c in x)


def dist_sq_scaled(scale: int, y: Sequence[int], c: Sequence[int]) -> int:
    s = int(scale)
    return sum((int(yi) - s * int(ci)) ** 2 for yi, ci in zip(y, c, strict=True))


def decode_2d8_scaled(scale: int, y: Sequence[int]) -> list[int]:
    """Exact Conway-Sloane nearest-point decoder onto even coset `2D_8` for `y / scale`."""
    s = int(scale)
    ys = [int(t) for t in y]
    zs = [(yi + s) // (2 * s) for yi in ys]
    if sum(zs) % 2 == 0:
        return [2 * z for z in zs]
    # Pick lowest index maximizing |yi - 2*s*zi|
    best_idx = 0
    best_res = abs(ys[0] - 2 * s * zs[0])
    for i in range(1, 8):
        r = abs(ys[i] - 2 * s * zs[i])
        if r > best_res:
            best_res = r
            best_idx = i
    out = [2 * z for z in zs]
    yk = ys[best_idx]
    zk = zs[best_idx]
    alt = zk + 1 if yk >= 2 * s * zk else zk - 1
    out[best_idx] = 2 * alt
    return out


def decode_2e8_scaled(scale: int, y: Sequence[int]) -> list[int]:
    """Exact Conway-Sloane two-coset nearest-point decoder onto `2E_8` for `y / scale`."""
    s = int(scale)
    ys = [int(t) for t in y]
    c0 = decode_2d8_scaled(s, ys)
    y_shift = [yi - s for yi in ys]
    c1 = [u + 1 for u in decode_2d8_scaled(s, y_shift)]
    if dist_sq_scaled(s, ys, c0) <= dist_sq_scaled(s, ys, c1):
        return c0
    return c1


def voronoi_encode(q: int, v: Sequence[int]) -> list[int]:
    """NestQuant Definition 4.1 modulo-`q` codeword `v mod q in Z_q^8`."""
    qq = int(q)
    return [int(vi) % qq for vi in v]


def voronoi_decode(q: int, code: Sequence[int]) -> list[int]:
    """NestQuant Definition 4.1 Voronoi decoder `G c - q * Q_{2E_8}(G c / q)`."""
    qq = int(q)
    xc = mul_g(code)
    u = decode_2e8_scaled(qq, xc)
    return [xci - qq * ui for xci, ui in zip(xc, u, strict=True)]


def voronoi_overload(q: int, v: Sequence[int]) -> bool:
    """True iff `G v` lies outside the modulo-`q` Voronoi cell (wraps to a distinct coset rep)."""
    return voronoi_decode(q, voronoi_encode(q, v)) != mul_g(v)


def _decode_2d8_batch_float(y: np.ndarray) -> np.ndarray:
    """Vectorized float64 Conway-Sloane decoder onto even coset `2D_8` for shape `(..., 8)`."""
    z = np.floor((y + 1.0) * 0.5)
    rem = y - 2.0 * z
    parity = (np.sum(z.astype(np.int64), axis=-1) & 1) != 0
    if np.any(parity):
        idx = np.argmax(np.abs(rem), axis=-1)
        rows = np.nonzero(parity)
        sel_idx = idx[rows]
        sel_rem = rem[rows + (sel_idx,)]
        delta = np.where(sel_rem >= 0.0, 1.0, -1.0)
        z = z.copy()
        z[rows + (sel_idx,)] += delta
    return 2.0 * z


def decode_2e8_batch_float(y: np.ndarray) -> np.ndarray:
    """Vectorized float64 Conway-Sloane two-coset nearest-point decoder onto `2E_8`."""
    arr = np.asarray(y, dtype=np.float64)
    c0 = _decode_2d8_batch_float(arr)
    c1 = _decode_2d8_batch_float(arr - 1.0) + 1.0
    d0 = np.sum((arr - c0) ** 2, axis=-1, keepdims=True)
    d1 = np.sum((arr - c1) ** 2, axis=-1, keepdims=True)
    return np.where(d0 <= d1, c0, c1)


def voronoi_quantize_batch(
    x: np.ndarray,
    q: int,
    betas: Sequence[float] | np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Quantize a batch of 8D vectors `(N, 8)` using a multi-scale `2E_8` Voronoi codebook.

    Returns `(x_hat, chosen_scale_idx, overload_mask)`.
    """
    arr = np.asarray(x, dtype=np.float64)
    if arr.ndim != 2 or arr.shape[1] != 8:
        raise ValueError(f"Expected (N, 8) array, got {arr.shape}")
    beta_arr = np.asarray(betas, dtype=np.float64)
    n = arr.shape[0]
    best_hat = np.empty_like(arr)
    best_err = np.full(n, np.inf, dtype=np.float64)
    best_bidx = np.zeros(n, dtype=np.int32)
    best_ov = np.zeros(n, dtype=bool)
    qq = int(q)
    ginv4_t = GINV4_2E8.T
    g_t = G_2E8.T

    for bi, beta in enumerate(beta_arr):
        if beta <= 0.0:
            continue
        scaled = arr / beta
        lat_pt = decode_2e8_batch_float(scaled).astype(np.int64)
        # Basis coordinates v = (4*G^{-1} * lat_pt) / 4
        v = (lat_pt @ ginv4_t) // 4
        code = np.mod(v, qq)
        xc = (code @ g_t).astype(np.float64)
        u = decode_2e8_batch_float(xc / float(qq)).astype(np.int64)
        x_rep = (code @ g_t) - qq * u
        cand = x_rep.astype(np.float64) * beta
        err = np.sum((arr - cand) ** 2, axis=-1)
        ov = np.any(x_rep != lat_pt, axis=-1)
        better = err < best_err
        best_hat[better] = cand[better]
        best_err[better] = err[better]
        best_bidx[better] = bi
        best_ov[better] = ov[better]
    return best_hat, best_bidx, best_ov


def voronoi_dequant_gemv_numpy(
    codes: np.ndarray,
    scales: np.ndarray,
    x: np.ndarray,
    q: int,
) -> np.ndarray:
    """Reference fused `2E_8` Voronoi dequantize-GEMV in exact IEEE-754 float32 (no FMA).

    `codes`: int32 `(M, K_blocks, 8)` with entries in `[0, q)`.
    `scales`: float32 `(M, K_blocks)`.
    `x`: float32 `(K_blocks * 8,)`.
    Returns float32 `(M,)`.
    """
    codes_i = np.asarray(codes, dtype=np.int64)
    scales_f = np.asarray(scales, dtype=np.float32)
    x_f = np.asarray(x, dtype=np.float32)
    m, kb, d = codes_i.shape
    if d != 8:
        raise ValueError(f"Expected last dim 8, got {d}")
    qq = int(q)
    out = np.zeros(m, dtype=np.float32)
    for r in range(m):
        acc = np.float32(0.0)
        for b in range(kb):
            rep = voronoi_decode(qq, codes_i[r, b])
            sc = scales_f[r, b]
            base = b * 8
            for k in range(8):
                w = np.float32(np.float32(rep[k]) * sc)
                acc = np.float32(acc + np.float32(w * x_f[base + k]))
        out[r] = acc
    return out
