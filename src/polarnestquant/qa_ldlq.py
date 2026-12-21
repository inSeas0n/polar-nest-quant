"""NestQuant Lemma 4.2 Quantization-Aware LDLQ (QA-LDLQ) Engine.

Provides exact cleared-denominator integer laws matching `PolarNestQuant.QALDLQ`
plus matrix-product block-LDLQ / QA-LDLQ / RTN quantizers for heavy-tailed LLM regimes.
"""

from __future__ import annotations

from typing import Sequence

import numpy as np

from polarnestquant.e8_voronoi import voronoi_quantize_batch


def qa_loss_scaled(h: int, j: int, w: int, u: int) -> int:
    """Cleared-denominator `(h + j) * ((w - u)^2 * h + u^2 * j)`."""
    return (h + j) * ((w - u) * (w - u) * h + u * u * j)


def schur_floor_scaled(h: int, j: int, w: int) -> int:
    """Exact Lemma 4.2 cleared-denominator Schur floor `w^2 * h * j`."""
    return w * w * h * j


def naive_loss_scaled(h: int, j: int, w: int) -> int:
    """Naive LDLQ (`J = 0`, `u = w`) cleared-denominator loss `(h + j) * w^2 * j`."""
    return qa_loss_scaled(h, j, w, w)


def _block_ldlt_8(h_mat: np.ndarray) -> tuple[np.ndarray, list[np.ndarray]]:
    """Block Cholesky/LDL^T of symmetric positive definite `H` into 8x8 diagonal blocks.

    Returns `(U_feedback, D_blocks)` where `H = U_feedback.T @ diag(D_blocks) @ U_feedback`
    with unit upper-triangular block `U_feedback` (`U_ii = I_8`) for backward LDLQ sweeps.
    """
    d = h_mat.shape[0]
    if d % 8 != 0:
        raise ValueError(f"Dimension must be multiple of 8, got {d}")
    nb = d // 8
    # Standard right-to-left block LDL^T: factor H from last block down to block 0
    # Equivalently reverse block order, run forward block LDL^T, then reverse back.
    work = h_mat.astype(np.float64).copy()
    u_blocks = np.eye(d, dtype=np.float64)
    d_blocks: list[np.ndarray] = [np.eye(8, dtype=np.float64) for _ in range(nb)]
    for b in range(nb - 1, -1, -1):
        s = b * 8
        e = s + 8
        piv = work[s:e, s:e].copy()
        # Symmetrize & tiny jitter guard
        piv = 0.5 * (piv + piv.T)
        piv_inv = np.linalg.inv(piv)
        d_blocks[b] = piv
        if b > 0:
            # L_prev = work[0:s, s:e] @ piv_inv -> feedback for earlier blocks into block b
            cross = work[0:s, s:e]
            gain = cross @ piv_inv  # (s, 8)
            u_blocks[0:s, s:e] = gain
            work[0:s, 0:s] -= gain @ cross.T
    return u_blocks, d_blocks


def _ldlq_sweep_2e8(
    w_target: np.ndarray,
    h_eff: np.ndarray,
    q: int,
    betas: Sequence[float] | np.ndarray,
) -> np.ndarray:
    """Block-8D LDLQ sweep targeting `w_target` under effective Hessian `h_eff` using `2E_8` Voronoi codes."""
    m, d = w_target.shape
    nb = d // 8
    u_fb, _ = _block_ldlt_8(h_eff)
    w_hat = np.zeros_like(w_target, dtype=np.float64)
    # Sweep from block 0 to nb-1: because H = U D U^T with U block-upper-triangular,
    # residual (w_hat - w_target) @ U[:, b] equals
    # (w_hat_b - w_target_b) + sum_{a < b} (w_hat_a - w_target_a) @ U_{ab}.
    for b in range(nb):
        s = b * 8
        e = s + 8
        target_b = w_target[:, s:e].copy()
        if b > 0:
            err_prev = w_hat[:, :s] - w_target[:, :s]
            target_b -= err_prev @ u_fb[:s, s:e]
        q_b, _, _ = voronoi_quantize_batch(target_b, q=q, betas=betas)
        w_hat[:, s:e] = q_b
    return w_hat


def _estimate_relative_quant_noise(q: int, n_scales: int) -> float:
    """Analytical + calibrated relative quantization-noise variance `eta = E[||e||^2] / E[||w||^2]`."""
    # For 2E_8 Voronoi code of alphabet size q (log2(q) bpw) with multi-scale beta-union,
    # G(E_8) = 929/12960 ~ 0.07168; effective Gaussian rate-distortion floor is ~2^(-2*b) * (2*pi*e*G(E_8)).
    # For heavy-tailed LLM weights with finite K scales, overload + granular factor adds ~1.35x.
    bpw = float(np.log2(q))
    base_nmse = (929.0 / 12960.0) * (2.0 * np.pi * np.e) * (2.0 ** (-2.0 * bpw))
    scale_factor = 1.0 + 0.45 / max(1, n_scales)
    return float(min(0.45, max(1e-4, base_nmse * scale_factor)))


def quantize_matrix_qaldlq(
    w: np.ndarray,
    h_mat: np.ndarray,
    q: int,
    betas: Sequence[float] | np.ndarray,
    noise_ratio: float | None = None,
    j_mat: np.ndarray | None = None,
) -> tuple[np.ndarray, float]:
    """NestQuant Lemma 4.2 Quantization-Aware LDLQ (QA-LDLQ).

    Computes exact MMSE Hessian-aware shrinkage `W_tilde = W @ H @ (H + J)^{-1}`
    where `J` is the activation quantization-noise covariance matrix (either supplied
    directly via `j_mat` from calibrated `X_hat - X`, or modeled as `eta * diag(H)`),
    followed by an LDLQ feedback sweep under `H_eff = H + J` onto multi-scale `2E_8`
    Voronoi codes.
    """
    w_f = np.asarray(w, dtype=np.float64)
    h_f = np.asarray(h_mat, dtype=np.float64)
    h_sym = 0.5 * (h_f + h_f.T)
    if j_mat is not None:
        j_f = np.asarray(j_mat, dtype=np.float64)
        j_sym = 0.5 * (j_f + j_f.T)
        eta = float(np.trace(j_sym) / max(float(np.trace(h_sym)), 1e-12))
    else:
        eta = (
            _estimate_relative_quant_noise(q, len(betas))
            if noise_ratio is None
            else float(noise_ratio)
        )
        h_diag = np.maximum(np.diag(h_sym), 1e-8)
        j_sym = np.diag(eta * h_diag)
    h_eff = h_sym + j_sym
    # Lemma 4.2 exact shrinkage: W_tilde = W @ H @ (H + J)^{-1}
    w_tilde = w_f @ np.linalg.solve(h_eff, h_sym).T
    w_hat = _ldlq_sweep_2e8(w_tilde, h_eff, q=q, betas=betas)
    return w_hat, eta


def quantize_matrix_naive_ldlq(
    w: np.ndarray,
    h_mat: np.ndarray,
    q: int,
    betas: Sequence[float] | np.ndarray,
) -> np.ndarray:
    """Naive LDLQ (`J = 0`, zero quantization-aware shrinkage) onto the same `2E_8` Voronoi codebook."""
    w_f = np.asarray(w, dtype=np.float64)
    h_f = np.asarray(h_mat, dtype=np.float64)
    h_sym = 0.5 * (h_f + h_f.T)
    return _ldlq_sweep_2e8(w_f, h_sym, q=q, betas=betas)


def quantize_matrix_rtn(w: np.ndarray, q: int, group_size: int = 8) -> np.ndarray:
    """Standard per-group Round-To-Nearest (RTN) uniform scalar quantization at `q` levels (`log2(q)` bpw)."""
    w_f = np.asarray(w, dtype=np.float64)
    m, d = w_f.shape
    w_hat = np.empty_like(w_f)
    levels = max(2, int(q))
    half = (levels - 1) / 2.0
    for s in range(0, d, group_size):
        e = min(d, s + group_size)
        blk = w_f[:, s:e]
        amax = np.max(np.abs(blk), axis=1, keepdims=True)
        step = np.where(amax > 0.0, amax / half, 1.0)
        q_idx = np.clip(np.round(blk / step), -half, half)
        w_hat[:, s:e] = q_idx * step
    return w_hat
