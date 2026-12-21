/-
  VerifyAxioms.lean — Exhaustive `#print axioms` Audit Gate for PolarNestQuant v1.0.0.
  Audits ALL 84 owned Pure-Init Lean 4.37.0 theorems across all 4 modules:
    - PolarNestQuant.E8Voronoi     (26 theorems; ZERO Classical.choice)
    - PolarNestQuant.QALDLQ        (20 theorems; ZERO Classical.choice)
    - PolarNestQuant.PolarConstrD  (20 theorems; ZERO Classical.choice)
    - PolarNestQuant.QuantGoodness (18 theorems; ZERO Classical.choice)
  Strict axiom ceiling: <= {propext, Quot.sound}.
  ZERO Mathlib, ZERO Classical.choice, ZERO sorryAx, ZERO native_decide,
  ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler, ZERO grind.
-/
import PolarNestQuant

-- Module 1: PolarNestQuant.E8Voronoi (26 theorems)
#print axioms PolarNestQuant.E8Voronoi.matG_mul_ginv4_right
#print axioms PolarNestQuant.E8Voronoi.ginv4_mul_matG_left
#print axioms PolarNestQuant.E8Voronoi.gramG_diag
#print axioms PolarNestQuant.E8Voronoi.gramG_entries_mod4
#print axioms PolarNestQuant.E8Voronoi.gramG_diag_mod8
#print axioms PolarNestQuant.E8Voronoi.matG_PLU_factorization
#print axioms PolarNestQuant.E8Voronoi.matG_det_eq_256
#print axioms PolarNestQuant.E8Voronoi.mulGInv4_mulG
#print axioms PolarNestQuant.E8Voronoi.mulG_same_parity
#print axioms PolarNestQuant.E8Voronoi.mulG_sum_mod4
#print axioms PolarNestQuant.E8Voronoi.mulG_is2E8
#print axioms PolarNestQuant.E8Voronoi.is2E8_normSq_mod8
#print axioms PolarNestQuant.E8Voronoi.is2E8_add
#print axioms PolarNestQuant.E8Voronoi.is2E8_neg
#print axioms PolarNestQuant.E8Voronoi.is2E8_scale
#print axioms PolarNestQuant.E8Voronoi.is2E8_iff_mulG_invG
#print axioms PolarNestQuant.E8Voronoi.decode2D8_mem
#print axioms PolarNestQuant.E8Voronoi.decode2E8_mem
#print axioms PolarNestQuant.E8Voronoi.decode2D8_optimal
#print axioms PolarNestQuant.E8Voronoi.decode2E8_optimal
#print axioms PolarNestQuant.E8Voronoi.decode2E8_fixed_point
#print axioms PolarNestQuant.E8Voronoi.decode2E8_idempotent
#print axioms PolarNestQuant.E8Voronoi.voronoiEncode_bounds
#print axioms PolarNestQuant.E8Voronoi.voronoiDecode_coset_sound
#print axioms PolarNestQuant.E8Voronoi.voronoiDecode_min_norm
#print axioms PolarNestQuant.E8Voronoi.voronoi_interior_exact_recovery

-- Module 2: PolarNestQuant.QALDLQ (20 theorems)
#print axioms PolarNestQuant.QALDLQ.lemma42_completion_of_square
#print axioms PolarNestQuant.QALDLQ.schur_floor_nonneg
#print axioms PolarNestQuant.QALDLQ.qa_loss_ge_schur_floor
#print axioms PolarNestQuant.QALDLQ.qa_loss_attains_schur_floor
#print axioms PolarNestQuant.QALDLQ.qa_loss_strictly_gt_of_ne_opt
#print axioms PolarNestQuant.QALDLQ.naive_ldlq_bias_penalty_identity
#print axioms PolarNestQuant.QALDLQ.qa_ldlq_strictly_dominates_naive
#print axioms PolarNestQuant.QALDLQ.qa_shrink_rat_attains_schur
#print axioms PolarNestQuant.QALDLQ.qa_shrink_factor_in_unit_interval
#print axioms PolarNestQuant.QALDLQ.block_qa_loss_ge_schur
#print axioms PolarNestQuant.QALDLQ.block_qa_strictly_dominates_naive
#print axioms PolarNestQuant.QALDLQ.betaUnionListCost_le_mem
#print axioms PolarNestQuant.QALDLQ.beta_granular_inner_strictly_wins
#print axioms PolarNestQuant.QALDLQ.beta_overload_outer_caps_distortion
#print axioms PolarNestQuant.QALDLQ.beta_overload_selects_outer
#print axioms PolarNestQuant.QALDLQ.bellmanMinPrefix_le
#print axioms PolarNestQuant.QALDLQ.betaDP_step_le_split
#print axioms PolarNestQuant.QALDLQ.betaDP_monotone_in_scales
#print axioms PolarNestQuant.QALDLQ.betaDP_nonneg
#print axioms PolarNestQuant.QALDLQ.betaDP_le_any_valid_partition

-- Module 3: PolarNestQuant.PolarConstrD (20 theorems)
#print axioms PolarNestQuant.PolarConstrD.binary_decomp_exact
#print axioms PolarNestQuant.PolarConstrD.binary_add_carry_law
#print axioms PolarNestQuant.PolarConstrD.binary_neg_law
#print axioms PolarNestQuant.PolarConstrD.int_add_bits
#print axioms PolarNestQuant.PolarConstrD.int_neg_bits
#print axioms PolarNestQuant.PolarConstrD.constrD_zero_mem
#print axioms PolarNestQuant.PolarConstrD.constrD_add_closed
#print axioms PolarNestQuant.PolarConstrD.constrD_neg_closed
#print axioms PolarNestQuant.PolarConstrD.constrD_sub_closed
#print axioms PolarNestQuant.PolarConstrD.constrD_contains_4Z
#print axioms PolarNestQuant.PolarConstrD.constrD_monotone_in_codes
#print axioms PolarNestQuant.PolarConstrD.log2Det_le_bottom
#print axioms PolarNestQuant.PolarConstrD.log2Det_ge_nested_lower
#print axioms PolarNestQuant.PolarConstrD.det_volume_index_identity
#print axioms PolarNestQuant.PolarConstrD.arikan_capacity_upgrade
#print axioms PolarNestQuant.PolarConstrD.arikan_capacity_strict_upgrade
#print axioms PolarNestQuant.PolarConstrD.bhattacharyya_plus_strict_decay
#print axioms PolarNestQuant.PolarConstrD.bhattacharyya_minus_lt_one
#print axioms PolarNestQuant.PolarConstrD.bhattacharyya_minus_gt_z
#print axioms PolarNestQuant.PolarConstrD.bhattacharyya_sum_conservation

-- Module 4: PolarNestQuant.QuantGoodness (18 theorems)
#print axioms PolarNestQuant.QuantGoodness.gRogers_lt_gE8
#print axioms PolarNestQuant.QuantGoodness.gE8_lt_gD4Lower
#print axioms PolarNestQuant.QuantGoodness.gD4Lower_sq_lt_gD4Sq
#print axioms PolarNestQuant.QuantGoodness.gD4Sq_lt_gD4Upper_sq
#print axioms PolarNestQuant.QuantGoodness.gD4Upper_lt_gZ
#print axioms PolarNestQuant.QuantGoodness.gE8_sq_lt_gD4Sq
#print axioms PolarNestQuant.QuantGoodness.gD4Sq_lt_gZ_sq
#print axioms PolarNestQuant.QuantGoodness.gD4_dedekind_lower_cut
#print axioms PolarNestQuant.QuantGoodness.gD4_dedekind_upper_cut
#print axioms PolarNestQuant.QuantGoodness.nsm_complete_strict_chain
#print axioms PolarNestQuant.QuantGoodness.e8_vs_z_exact_ratio
#print axioms PolarNestQuant.QuantGoodness.e8_mse_reduction_ge_13pct
#print axioms PolarNestQuant.QuantGoodness.e8_mse_reduction_gt_13_9pct
#print axioms PolarNestQuant.QuantGoodness.d4_mse_reduction_gt_8pct
#print axioms PolarNestQuant.QuantGoodness.thm4_polar_dominates_e8
#print axioms PolarNestQuant.QuantGoodness.thm4_finite_blocklength_overhead_beats_e8
#print axioms PolarNestQuant.QuantGoodness.thm4_finite_blocklength_beats_z
#print axioms PolarNestQuant.QuantGoodness.checkNSMHierarchy_eq_true
