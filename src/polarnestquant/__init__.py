"""PolarNestQuant v1.0.0 — Polar Lattice Quantization Goodness + NestQuant Voronoi Codes & QA-LDLQ."""

from __future__ import annotations

from polarnestquant.beta_dp import (
    beta_dp,
    beta_scale_cost,
    beta_union_two_cost,
    fit_beta_scales_dp,
    sample_seg_cost,
)
from polarnestquant.e8_voronoi import (
    G_2E8,
    GINV4_2E8,
    decode_2d8_scaled,
    decode_2e8_batch_float,
    decode_2e8_scaled,
    inv_g,
    is_2e8,
    mul_g,
    mul_ginv4,
    voronoi_decode,
    voronoi_dequant_gemv_numpy,
    voronoi_encode,
    voronoi_overload,
    voronoi_quantize_batch,
)
from polarnestquant.polar_constr_d import (
    G_D4_EXACT,
    G_E8_EXACT,
    G_ROGERS_UPPER,
    G_Z_EXACT,
    arikan_bhattacharyya,
    check_nsm_hierarchy,
    check_polar_beats_e8,
    constr_d_step,
    empirical_polar_constr_d_nsm,
    log2_det_constr_d,
)
from polarnestquant.qa_ldlq import (
    naive_loss_scaled,
    qa_loss_scaled,
    quantize_matrix_naive_ldlq,
    quantize_matrix_qaldlq,
    quantize_matrix_rtn,
    schur_floor_scaled,
)

__version__ = "1.0.0"

__all__ = [
    "__version__",
    "G_2E8",
    "GINV4_2E8",
    "G_E8_EXACT",
    "G_D4_EXACT",
    "G_Z_EXACT",
    "G_ROGERS_UPPER",
    "mul_g",
    "mul_ginv4",
    "inv_g",
    "is_2e8",
    "decode_2d8_scaled",
    "decode_2e8_scaled",
    "decode_2e8_batch_float",
    "voronoi_encode",
    "voronoi_decode",
    "voronoi_overload",
    "voronoi_quantize_batch",
    "voronoi_dequant_gemv_numpy",
    "qa_loss_scaled",
    "schur_floor_scaled",
    "naive_loss_scaled",
    "quantize_matrix_qaldlq",
    "quantize_matrix_naive_ldlq",
    "quantize_matrix_rtn",
    "beta_scale_cost",
    "beta_union_two_cost",
    "sample_seg_cost",
    "beta_dp",
    "fit_beta_scales_dp",
    "constr_d_step",
    "log2_det_constr_d",
    "arikan_bhattacharyya",
    "check_nsm_hierarchy",
    "check_polar_beats_e8",
    "empirical_polar_constr_d_nsm",
]
