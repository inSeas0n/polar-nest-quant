import PolarNestQuant

/-!
# PolarNestQuant v1.0.0 — Palomar Challenge & Zero-Choice Axiom Pins (`Challenge.lean`)
Tier-1 trusted specification surface (`<= 5%` of owned LOC; vendor excluded).
Restates 20 headline theorems across all 4 Pure-Init Lean 4.37.0 modules and pins
their exact axiom footprints strictly within `{propext, Quot.sound}` (`0 Classical.choice`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarNestQuant.Challenge

open ConstellationCore
open PolarNestQuant.E8Voronoi
open PolarNestQuant.QALDLQ
open PolarNestQuant.PolarConstrD
open PolarNestQuant.QuantGoodness

-- Definitional unfolding checks (by rfl)
example (x : Vec8) : is2E8 x = (sameParity8 x ∧ Vec8.sum x % 4 = 0) := rfl
example (h j w u : Int) : qaLoss h j w u = (w - u) * (w - u) * h + u * u * j := rfl
example (n k0 k1 : Nat) : log2DetConstrD n k0 k1 = 2 * n - (k0 + k1) := rfl
example (z : RatQ) : zPlus z = RatQ.mul z z := rfl
example : gE8 = ⟨929, 12960, by decide⟩ := rfl

-- Module 1: E8Voronoi (5 headline theorems)
example : ∀ (i j : Fin 8), matMul8 matG matGInv4 i j = matScaleId8 4 i j := matG_mul_ginv4_right
example : permSign = 1 ∧ diagProd8 matL = 1 ∧ diagProd8 matU = 256 ∧
    permSign * diagProd8 matL * diagProd8 matU = 256 := matG_det_eq_256
example (x : Vec8) (hx : is2E8 x) : Vec8.normSq x % 8 = 0 := is2E8_normSq_mod8 x hx
example (s : Int) (hs : 0 < s) (y c : Vec8) (hc : is2E8 c) :
    Vec8.distSqScaled s y (decode2E8Scaled s y) ≤ Vec8.distSqScaled s y c :=
  decode2E8_optimal s hs y c hc
example (q : Int) (hq : 2 ≤ q) (v : Vec8) (hint : strictVoronoiInterior q (mulG v)) :
    voronoiDecode q (voronoiEncode q v) = mulG v ∧ voronoiOverload q v = false :=
  voronoi_interior_exact_recovery q hq v hint

-- Module 2: QALDLQ (5 headline theorems)
example (h j w u : Int) : qaLossScaled h j w u =
    ((h + j) * u - w * h) * ((h + j) * u - w * h) + schurFloorScaled h j w :=
  lemma42_completion_of_square h j w u
example (h j w : Int) (hj : 0 < j) (hw : w ≠ 0) :
    schurFloorScaled h j w < naiveLossScaled h j w :=
  qa_ldlq_strictly_dominates_naive h j w hj hw
example (h j w : Int) (hhj : 0 < h + j) : RatQ.eqv
    (qaLossRat (RatQ.ofInt h) (RatQ.ofInt j) (RatQ.ofInt w) (qaShrinkRat h j w hhj))
    (schurFloorRat h j w hhj) := qa_shrink_rat_attains_schur h j w hhj
example (b1 b2 r r_cov ov_pen : Int) (hb1 : 0 < b1) (hord : b1 < b2) (hgran : r ≤ b1 * r_cov) :
    betaUnionTwoCost b1 b2 r r_cov ov_pen < b2 * b2 :=
  beta_granular_inner_strictly_wins b1 b2 r r_cov ov_pen hb1 hord hgran
example (segCost : Nat → Nat → Int) {k n : Nat} {cost : Int}
    (hp : ValidPartition segCost k n cost) : betaDP segCost k n ≤ cost :=
  betaDP_le_any_valid_partition segCost hp

-- Module 3: PolarConstrD (5 headline theorems)
example (a b u v z1 z2 : Int) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    bit0 (a + 2 * u + 4 * z1 + (b + 2 * v + 4 * z2)) = xorBit a b ∧
    bit1 (a + 2 * u + 4 * z1 + (b + 2 * v + 4 * z2)) = (u + v + andBit a b) % 2 :=
  binary_add_carry_law a b u v z1 z2 ha hb hu hv
example {n : Nat} (C0 C1 : LinearBinaryCode n)
    (hcarry : ∀ a b : VecN n, C0.mem a → C0.mem b → C1.mem (vecAnd a b))
    (x y : VecN n) (hx : inConstrD C0 C1 x) (hy : inConstrD C0 C1 y) :
    inConstrD C0 C1 (vecAdd x y) := constrD_add_closed C0 C1 hcarry x y hx hy
example (n k0 k1 : Nat) (h01 : k0 ≤ k1) (h1n : k1 ≤ n) :
    2 * (n - k1) ≤ log2DetConstrD n k0 k1 := log2Det_ge_nested_lower n k0 k1 h01 h1n
example (I I_minus I_plus : RatQ)
    (hcons : RatQ.eqv (RatQ.add I_minus I_plus) (RatQ.add I I)) (hdeg : RatQ.lt I_minus I) :
    RatQ.lt I I_plus := arikan_capacity_strict_upgrade I I_minus I_plus hcons hdeg
example (z : RatQ) (hpos : RatQ.lt RatQ.zero z) (hlt1 : RatQ.lt z RatQ.one) :
    RatQ.lt (zPlus z) z := bhattacharyya_plus_strict_decay z hpos hlt1

-- Module 4: QuantGoodness (5 headline theorems)
example : RatQ.lt gRogersUpper gE8 ∧ RatQ.lt gE8 gD4Lower ∧
    RatQ.lt (RatQ.sq gD4Lower) gD4Sq ∧ RatQ.lt gD4Sq (RatQ.sq gD4Upper) ∧
    RatQ.lt gD4Upper gZ ∧ RatQ.lt gE8 gZ := nsm_complete_strict_chain
example : RatQ.le (RatQ.mul (RatQ.ofInt 100) gE8) (RatQ.mul (RatQ.ofInt 87) gZ) :=
  e8_mse_reduction_ge_13pct
example (q : RatQ) (hq : RatQ.lt RatQ.zero q) (hge : RatQ.le gD4Sq (RatQ.sq q)) :
    RatQ.lt gD4Lower q := gD4_dedekind_lower_cut q hq hge
example (n : Nat) (hn : 8 ≤ n) (gPolar factor : RatQ)
    (hfac_ub : RatQ.le factor ⟨6, 5, by decide⟩)
    (hbound : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n + 2 : Int)))
      (RatQ.mul (RatQ.ofInt (n : Int)) (RatQ.mul factor gRogersUpper))) :
    RatQ.lt gPolar gE8 := thm4_polar_dominates_e8 n hn gPolar factor hfac_ub hbound
example (n : Nat) (hn : 16 ≤ n) (gPolar factor : RatQ)
    (hfac_ub : RatQ.le factor ⟨21, 20, by decide⟩)
    (hbound : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n : Int)))
      (RatQ.mul (RatQ.ofInt (n + 2 : Int)) (RatQ.mul factor gRogersUpper))) :
    RatQ.lt gPolar gE8 := thm4_finite_blocklength_overhead_beats_e8 n hn gPolar factor hfac_ub hbound

-- Exact #guard_msgs zero-Choice axiom pins across all 20 headline theorems
/-- info: 'PolarNestQuant.E8Voronoi.matG_mul_ginv4_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.E8Voronoi.matG_mul_ginv4_right
/-- info: 'PolarNestQuant.E8Voronoi.matG_det_eq_256' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.E8Voronoi.matG_det_eq_256
/-- info: 'PolarNestQuant.E8Voronoi.is2E8_normSq_mod8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.E8Voronoi.is2E8_normSq_mod8
/-- info: 'PolarNestQuant.E8Voronoi.decode2E8_optimal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.E8Voronoi.decode2E8_optimal
/-- info: 'PolarNestQuant.E8Voronoi.voronoi_interior_exact_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.E8Voronoi.voronoi_interior_exact_recovery
/-- info: 'PolarNestQuant.QALDLQ.lemma42_completion_of_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QALDLQ.lemma42_completion_of_square
/-- info: 'PolarNestQuant.QALDLQ.qa_ldlq_strictly_dominates_naive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QALDLQ.qa_ldlq_strictly_dominates_naive
/-- info: 'PolarNestQuant.QALDLQ.qa_shrink_rat_attains_schur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QALDLQ.qa_shrink_rat_attains_schur
/-- info: 'PolarNestQuant.QALDLQ.beta_granular_inner_strictly_wins' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QALDLQ.beta_granular_inner_strictly_wins
/-- info: 'PolarNestQuant.QALDLQ.betaDP_le_any_valid_partition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QALDLQ.betaDP_le_any_valid_partition
/-- info: 'PolarNestQuant.PolarConstrD.binary_add_carry_law' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.PolarConstrD.binary_add_carry_law
/-- info: 'PolarNestQuant.PolarConstrD.constrD_add_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.PolarConstrD.constrD_add_closed
/-- info: 'PolarNestQuant.PolarConstrD.log2Det_ge_nested_lower' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.PolarConstrD.log2Det_ge_nested_lower
/-- info: 'PolarNestQuant.PolarConstrD.arikan_capacity_strict_upgrade' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.PolarConstrD.arikan_capacity_strict_upgrade
/-- info: 'PolarNestQuant.PolarConstrD.bhattacharyya_plus_strict_decay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.PolarConstrD.bhattacharyya_plus_strict_decay
/-- info: 'PolarNestQuant.QuantGoodness.nsm_complete_strict_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QuantGoodness.nsm_complete_strict_chain
/-- info: 'PolarNestQuant.QuantGoodness.e8_mse_reduction_ge_13pct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QuantGoodness.e8_mse_reduction_ge_13pct
/-- info: 'PolarNestQuant.QuantGoodness.gD4_dedekind_lower_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QuantGoodness.gD4_dedekind_lower_cut
/-- info: 'PolarNestQuant.QuantGoodness.thm4_polar_dominates_e8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QuantGoodness.thm4_polar_dominates_e8
/-- info: 'PolarNestQuant.QuantGoodness.thm4_finite_blocklength_overhead_beats_e8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PolarNestQuant.QuantGoodness.thm4_finite_blocklength_overhead_beats_e8

end PolarNestQuant.Challenge
