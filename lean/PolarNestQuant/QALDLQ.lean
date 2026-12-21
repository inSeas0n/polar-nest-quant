/-
  PolarNestQuant.QALDLQ — NestQuant Lemma 4.2 Quantization-Aware LDLQ (QA-LDLQ)
  Exact Completion-of-Square, Schur Floor, Strict Dominance Over Naive LDLQ,
  and Appendix F Multi-Scale Beta-Union Granular/Overload & Bellman DP Optimality.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx, 0 native_decide).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import Vendor.ConstellationCoreSingle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarNestQuant.QALDLQ

open ConstellationCore

/-! ### Part 1: NestQuant Lemma 4.2 Exact Cleared-Denominator QA-LDLQ Theory -/

/-- Quadratic Hessian + quantization-noise loss `(w - u)^2 * h + u^2 * j`. -/
def qaLoss (h j w u : Int) : Int :=
  (w - u) * (w - u) * h + u * u * j

/-- Cleared-denominator scaled loss `(h + j) * qaLoss(h, j, w, u)`. -/
def qaLossScaled (h j w u : Int) : Int :=
  (h + j) * qaLoss h j w u

/-- Exact cleared-denominator Schur floor `w^2 * h * j`. -/
def schurFloorScaled (h j w : Int) : Int :=
  w * w * h * j

/-- Naive LDLQ (`J = 0`) chooses `u = w`, incurring scaled loss `(h + j) * w^2 * j`. -/
def naiveLossScaled (h j w : Int) : Int :=
  qaLossScaled h j w w

/-- Exact `RatQ` QA-LDLQ optimal shrunk weight `w_tilde = (w * h) / (h + j)`. -/
def qaShrinkRat (h j w : Int) (hhj : 0 < h + j) : RatQ :=
  ⟨w * h, (h + j).toNat, RatQ.int_toNat_pos_of_pos hhj⟩

/-- Exact `RatQ` QA-LDLQ loss `(w - u)^2 * h + u^2 * j`. -/
def qaLossRat (h j w u : RatQ) : RatQ :=
  RatQ.add (RatQ.mul (RatQ.sq (RatQ.sub w u)) h) (RatQ.mul (RatQ.sq u) j)

/-- Exact `RatQ` Schur floor `(w^2 * h * j) / (h + j)`. -/
def schurFloorRat (h j w : Int) (hhj : 0 < h + j) : RatQ :=
  ⟨w * w * h * j, (h + j).toNat, RatQ.int_toNat_pos_of_pos hhj⟩

private theorem int_sq_pos_of_ne_zero {d : Int} (hd : d ≠ 0) : 0 < d * d := by
  cases d with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hd rfl)
    | succ m =>
      have hm : (0 : Int) < ((m + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.succ_pos m)
      exact Int.mul_pos hm hm
  | negSucc n =>
    have hsq : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [hsq]
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

private theorem int_sub_ne_zero_of_ne {a b : Int} (h : a ≠ b) : a - b ≠ 0 := by
  intro hz
  apply h
  have := Int.sub_add_cancel a b
  rw [hz, Int.zero_add] at this
  exact this.symm

private theorem int_add_sub_comm_assoc (a b c : Int) : a + b - c = a - c + b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]

/-- Theorem 1: Cleared-denominator Lemma 4.2 exact quadratic completion-of-square identity. -/
theorem lemma42_completion_of_square (h j w u : Int) :
    qaLossScaled h j w u =
      ((h + j) * u - w * h) * ((h + j) * u - w * h) + schurFloorScaled h j w := by
  unfold qaLossScaled qaLoss schurFloorScaled
  have e1 : (w - u) * (w - u) = w * w - 2 * w * u + u * u := by
    rw [RatQ.int_sub_sq_expand, int_add_sub_comm_assoc]
  have e2 : (h + j) * ((w - u) * (w - u) * h + u * u * j) =
      (h + j) * (w * w * h) - (h + j) * (2 * w * u * h) + (h + j) * ((h + j) * (u * u)) := by
    rw [e1]
    have a1 : (w * w - 2 * w * u + u * u) * h + u * u * j =
        w * w * h - 2 * w * u * h + (h + j) * (u * u) := by
      rw [Int.add_mul, Int.sub_mul, Int.add_assoc, Int.mul_comm (u * u) h, Int.mul_comm (u * u) j, ← Int.add_mul]
    rw [a1, Int.mul_add, Int.mul_sub]
  have e3 : ((h + j) * u - w * h) * ((h + j) * u - w * h) =
      (h + j) * ((h + j) * (u * u)) - (h + j) * (2 * w * u * h) + w * w * h * h := by
    rw [RatQ.int_sub_sq_expand]
    have t1 : (h + j) * u * ((h + j) * u) = (h + j) * ((h + j) * (u * u)) := by
      rw [Int.mul_assoc, Int.mul_left_comm u (h + j) u, ← Int.mul_assoc]
    have t2 : w * h * (w * h) = w * w * h * h := by
      rw [RatQ.int_mul4 w h w h, ← Int.mul_assoc (w * w) h h]
    have t3 : 2 * ((h + j) * u) * (w * h) = (h + j) * (2 * w * u * h) := by
      have c1 : 2 * ((h + j) * u) * (w * h) = (h + j) * (2 * u * (w * h)) := by
        rw [Int.mul_left_comm 2 (h + j) u, Int.mul_assoc (h + j)]
      have c2 : 2 * u * (w * h) = 2 * w * u * h := by
        rw [← Int.mul_assoc (2 * u) w h, Int.mul_right_comm 2 u w]
      rw [c1, c2]
    rw [t1, t2, t3, int_add_sub_comm_assoc]
  have e4 : (h + j) * (w * w * h) = w * w * h * h + w * w * h * j := by
    rw [Int.add_mul, Int.mul_comm h (w * w * h), Int.mul_comm j (w * w * h)]
  rw [e2, e3, e4]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have h4add : ∀ (a b c d : Int), a + b + c + d = d + c + a + b := by
    intro a b c d
    rw [Int.add_comm (a + b + c) d, ← Int.add_assoc d (a + b) c, Int.add_right_comm d (a + b) c]
    rw [Int.add_assoc (d + c) a b]
  exact h4add (w * w * h * h) (w * w * h * j) (-((h + j) * (2 * w * u * h))) ((h + j) * ((h + j) * (u * u)))

/-- Theorem 2: Schur floor nonnegativity `w^2 * h * j >= 0` for `h >= 0, j >= 0`. -/
theorem schur_floor_nonneg (h j w : Int) (hh : 0 ≤ h) (hj : 0 ≤ j) :
    0 ≤ schurFloorScaled h j w := by
  unfold schurFloorScaled
  exact Int.mul_nonneg (Int.mul_nonneg (RatQ.int_sq_nonneg w) hh) hj

/-- Theorem 3: Universal Schur lower bound `(h + j) * loss(u) >= w^2 * h * j`. -/
theorem qa_loss_ge_schur_floor (h j w u : Int) :
    schurFloorScaled h j w ≤ qaLossScaled h j w u := by
  rw [lemma42_completion_of_square]
  exact Int.le_add_of_nonneg_left (RatQ.int_sq_nonneg ((h + j) * u - w * h))

/-- Theorem 4: Exact Schur attainment whenever `(h + j) * u = w * h`. -/
theorem qa_loss_attains_schur_floor (h j w u : Int) (hopt : (h + j) * u = w * h) :
    qaLossScaled h j w u = schurFloorScaled h j w := by
  rw [lemma42_completion_of_square, hopt, Int.sub_self, Int.zero_mul, Int.zero_add]

/-- Theorem 5: Strict suboptimality whenever `(h + j) * u ≠ w * h`. -/
theorem qa_loss_strictly_gt_of_ne_opt (h j w u : Int) (hne : (h + j) * u ≠ w * h) :
    schurFloorScaled h j w < qaLossScaled h j w u := by
  rw [lemma42_completion_of_square]
  have hpos := int_sq_pos_of_ne_zero (int_sub_ne_zero_of_ne hne)
  exact Int.lt_add_of_pos_left (schurFloorScaled h j w) hpos

/-- Theorem 6: Exact naive-LDLQ (`J = 0`, `u = w`) bias penalty identity `(h+j)*loss(w) - schur = w^2 * j^2`. -/
theorem naive_ldlq_bias_penalty_identity (h j w : Int) :
    naiveLossScaled h j w - schurFloorScaled h j w = w * w * (j * j) := by
  unfold naiveLossScaled
  rw [lemma42_completion_of_square]
  have hd : (h + j) * w - w * h = w * j := by
    rw [Int.add_mul, Int.mul_comm h w, Int.mul_comm j w, Int.add_comm (w * h) (w * j), Int.add_sub_cancel]
  rw [hd, RatQ.int_mul4 w j w j, Int.add_sub_cancel]

/-- Theorem 7: Strict dominance of QA-LDLQ Schur floor over naive LDLQ for `w ≠ 0, j > 0`. -/
theorem qa_ldlq_strictly_dominates_naive (h j w : Int) (hj : 0 < j) (hw : w ≠ 0) :
    schurFloorScaled h j w < naiveLossScaled h j w := by
  have hdiff := naive_ldlq_bias_penalty_identity h j w
  have hpos : 0 < w * w * (j * j) := Int.mul_pos (int_sq_pos_of_ne_zero hw) (Int.mul_pos hj hj)
  rw [← hdiff] at hpos
  exact Int.sub_pos.mp hpos

/-- Theorem 8: Exact `RatQ` attainment: `qaLossRat(h, j, w, w_tilde) = w^2 h j / (h + j)`. -/
theorem qa_shrink_rat_attains_schur (h j w : Int) (hhj : 0 < h + j) :
    RatQ.eqv
      (qaLossRat (RatQ.ofInt h) (RatQ.ofInt j) (RatQ.ofInt w) (qaShrinkRat h j w hhj))
      (schurFloorRat h j w hhj) := by
  have hto : (((h + j).toNat : Int)) = h + j := Int.toNat_of_nonneg (Int.le_of_lt hhj)
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  simp only [qaLossRat, qaShrinkRat, schurFloorRat, RatQ.eqv, RatQ.add, RatQ.mul,
             RatQ.sq, RatQ.sub, RatQ.neg, RatQ.ofInt, Nat.mul_one, Nat.one_mul,
             Int.natCast_mul, hto, h1c, Int.mul_one]
  have hnum : w * (h + j) + -(w * h) = w * j := by
    rw [Int.mul_add, Int.add_comm (w * h) (w * j), Int.add_neg_cancel_right]
  rw [hnum]
  have a1 : w * j * (w * j) * h = w * w * h * j * j := by
    rw [RatQ.int_mul4 w j w j, Int.mul_right_comm (w * w) (j * j) h, Int.mul_assoc (w * w * h) j j]
  have a2 : w * h * (w * h) * j = w * w * h * j * h := by
    rw [RatQ.int_mul4 w h w h, ← Int.mul_assoc (w * w) h h, Int.mul_right_comm (w * w * h) h j]
  rw [a1, a2]
  have hsum :
      w * w * h * j * j * ((h + j) * (h + j)) + w * w * h * j * h * ((h + j) * (h + j)) =
      w * w * h * j * (h + j) * ((h + j) * (h + j)) := by
    rw [← Int.add_mul, ← Int.mul_add, Int.add_comm j h]
  rw [hsum]
  rw [Int.mul_assoc (w * w * h * j), Int.mul_assoc (w * w * h * j)]
  have hpow : (h + j) * ((h + j) * (h + j)) * (h + j) = (h + j) * (h + j) * ((h + j) * (h + j)) := by
    rw [← Int.mul_assoc (h + j) (h + j) (h + j), Int.mul_assoc ((h + j) * (h + j)) (h + j) (h + j)]
  rw [hpow]

/-- Theorem 9: QA-LDLQ contraction factor strictly lies in `(0, 1)` for `h > 0, j > 0`. -/
theorem qa_shrink_factor_in_unit_interval (h j : Int) (hh : 0 < h) (hj : 0 < j) :
    let fac : RatQ := ⟨h, (h + j).toNat, RatQ.int_toNat_pos_of_pos (Int.add_pos hh hj)⟩
    RatQ.lt RatQ.zero fac ∧ RatQ.lt fac RatQ.one := by
  have hhj : 0 < h + j := Int.add_pos hh hj
  have hto : (((h + j).toNat : Int)) = h + j := Int.toNat_of_nonneg (Int.le_of_lt hhj)
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  refine ⟨?_, ?_⟩
  · unfold RatQ.lt RatQ.zero RatQ.ofInt
    dsimp only []
    rw [Int.zero_mul, h1c, Int.mul_one]
    exact hh
  · unfold RatQ.lt RatQ.one RatQ.ofInt
    dsimp only []
    rw [hto, h1c, Int.mul_one, Int.one_mul]
    exact Int.lt_add_of_pos_right h hj

/-- Vector-level additive QA-LDLQ loss over a list of `(h, j, w, u)` entries. -/
def sumQALossScaled : List (Int × Int × Int × Int) → Int
  | [] => 0
  | (h, j, w, u) :: rest => qaLossScaled h j w u + sumQALossScaled rest

def sumSchurFloorScaled : List (Int × Int × Int × Int) → Int
  | [] => 0
  | (h, j, w, _) :: rest => schurFloorScaled h j w + sumSchurFloorScaled rest

def sumNaiveLossScaled : List (Int × Int × Int × Int) → Int
  | [] => 0
  | (h, j, w, _) :: rest => naiveLossScaled h j w + sumNaiveLossScaled rest

/-- Theorem 10: Block/vector-level QA-LDLQ Schur lower bound across arbitrary block length. -/
theorem block_qa_loss_ge_schur (xs : List (Int × Int × Int × Int)) :
    sumSchurFloorScaled xs ≤ sumQALossScaled xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨h, j, w, u⟩
    simp only [sumSchurFloorScaled, sumQALossScaled]
    exact RatQ.int_add_le_add (qa_loss_ge_schur_floor h j w u) ih

private theorem block_schur_le_naive (xs : List (Int × Int × Int × Int)) :
    sumSchurFloorScaled xs ≤ sumNaiveLossScaled xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨h, j, w, _⟩
    simp only [sumSchurFloorScaled, sumNaiveLossScaled, naiveLossScaled]
    exact RatQ.int_add_le_add (qa_loss_ge_schur_floor h j w w) ih

/-- Theorem 11: Block/vector-level QA-LDLQ beats naive LDLQ globally when `j > 0` and any `w ≠ 0`. -/
theorem block_qa_strictly_dominates_naive (xs : List (Int × Int × Int × Int))
    (hj : ∀ e ∈ xs, 0 < e.2.1)
    (hnz : ∃ e ∈ xs, e.2.2.1 ≠ 0) :
    sumSchurFloorScaled xs < sumNaiveLossScaled xs := by
  induction xs with
  | nil =>
    rcases hnz with ⟨_, hmem, _⟩
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨h, j, w, u⟩
    have hj_hd : 0 < j := hj (h, j, w, u) (List.Mem.head tl)
    have hj_tl : ∀ e ∈ tl, 0 < e.2.1 := fun e he => hj e (List.Mem.tail _ he)
    simp only [sumSchurFloorScaled, sumNaiveLossScaled]
    have hle_tl : sumSchurFloorScaled tl ≤ sumNaiveLossScaled tl := block_schur_le_naive tl
    if hw : w ≠ 0 then
      have hlt := qa_ldlq_strictly_dominates_naive h j w hj_hd hw
      exact Int.lt_of_lt_of_le (Int.add_lt_add_right hlt _) (Int.add_le_add_left hle_tl _)
    else
      have hle_hd : schurFloorScaled h j w ≤ naiveLossScaled h j w :=
        qa_loss_ge_schur_floor h j w w
      have hnz_tl : ∃ e ∈ tl, e.2.2.1 ≠ 0 := by
        rcases hnz with ⟨e, he, hne⟩
        cases he with
        | head => exact False.elim (hw hne)
        | tail _ hmem => exact ⟨e, hmem, hne⟩
      have hlt_tl := ih hj_tl hnz_tl
      exact Int.lt_of_le_of_lt (Int.add_le_add_right hle_hd _) (Int.add_lt_add_left hlt_tl _)

/-! ### Part 2: NestQuant Appendix F Multi-Scale `β`-Union Codebook & Bellman DP -/

def minInt (a b : Int) : Int := if a ≤ b then a else b

private theorem minInt_le_left (a b : Int) : minInt a b ≤ a := by
  unfold minInt
  split
  · exact Int.le_refl a
  · rename_i h; exact Int.le_of_lt (Int.lt_of_not_ge h)

private theorem minInt_le_right (a b : Int) : minInt a b ≤ b := by
  unfold minInt
  split
  · rename_i h; exact h
  · exact Int.le_refl b

/-- Distortion cost of scale `b` at vector norm `r`, covering radius `r_cov`, overload penalty `ov_pen`. -/
def betaScaleCost (b r r_cov ov_pen : Int) : Int :=
  b * b + if r > b * r_cov then ov_pen else 0

/-- Optimal two-scale `β`-union cost. -/
def betaUnionTwoCost (b1 b2 r r_cov ov_pen : Int) : Int :=
  minInt (betaScaleCost b1 r r_cov ov_pen) (betaScaleCost b2 r r_cov ov_pen)

/-- Optimal multi-scale `β`-union cost over a non-empty list of scales (non-overlapping patterns). -/
def betaUnionListCost (r r_cov ov_pen : Int) : List Int → Int
  | [] => 0
  | [b] => betaScaleCost b r r_cov ov_pen
  | b :: b2 :: bs => minInt (betaScaleCost b r r_cov ov_pen) (betaUnionListCost r r_cov ov_pen (b2 :: bs))

/-- Theorem 12: Multi-scale `β`-union cost is `≤` every candidate scale in the union. -/
theorem betaUnionListCost_le_mem (r r_cov ov_pen : Int) (bs : List Int) (b : Int) (hb : b ∈ bs) :
    betaUnionListCost r r_cov ov_pen bs ≤ betaScaleCost b r r_cov ov_pen := by
  induction bs with
  | nil => cases hb
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases hb with
      | head => exact Int.le_refl _
      | tail _ h => cases h
    | cons hd2 tl2 =>
      change minInt (betaScaleCost hd r r_cov ov_pen) (betaUnionListCost r r_cov ov_pen (hd2 :: tl2)) ≤
             betaScaleCost b r r_cov ov_pen
      cases hb with
      | head => exact minInt_le_left _ _
      | tail _ hmem =>
        exact Int.le_trans (minInt_le_right _ _) (ih hmem)

/-- Theorem 13: Granular-regime separation: when `r ≤ b1 * r_cov` and `0 < b1 < b2`, inner scale strictly beats outer. -/
theorem beta_granular_inner_strictly_wins (b1 b2 r r_cov ov_pen : Int)
    (hb1 : 0 < b1) (hord : b1 < b2) (hgran : r ≤ b1 * r_cov) :
    betaUnionTwoCost b1 b2 r r_cov ov_pen < b2 * b2 := by
  have hnot : ¬ (r > b1 * r_cov) := Int.not_lt.mpr hgran
  have hc1 : betaScaleCost b1 r r_cov ov_pen = b1 * b1 := by
    unfold betaScaleCost; simp only [hnot, ↓reduceIte, Int.add_zero]
  have hsq : b1 * b1 < b2 * b2 :=
    Int.lt_trans (Int.mul_lt_mul_of_pos_left hord hb1)
      (Int.mul_lt_mul_of_pos_right hord (Int.lt_trans hb1 hord))
  unfold betaUnionTwoCost
  rw [hc1]
  exact Int.lt_of_le_of_lt (minInt_le_left _ _) hsq

/-- Theorem 14: Overload-regime protection: outer scale caps distortion at `b2^2` when `r ≤ b2 * r_cov`. -/
theorem beta_overload_outer_caps_distortion (b1 b2 r r_cov ov_pen : Int)
    (houter : r ≤ b2 * r_cov) :
    betaUnionTwoCost b1 b2 r r_cov ov_pen ≤ b2 * b2 := by
  have hnot2 : ¬ (r > b2 * r_cov) := Int.not_lt.mpr houter
  have hc2 : betaScaleCost b2 r r_cov ov_pen = b2 * b2 := by
    unfold betaScaleCost; simp only [hnot2, ↓reduceIte, Int.add_zero]
  unfold betaUnionTwoCost
  rw [hc2]
  exact minInt_le_right _ _

/-- Theorem 15: When inner scale overloads past `b2^2`, union strictly selects the outer scale. -/
theorem beta_overload_selects_outer (b1 b2 r r_cov ov_pen : Int)
    (hov : r > b1 * r_cov) (houter : r ≤ b2 * r_cov) (hpen : b2 * b2 < b1 * b1 + ov_pen) :
    betaUnionTwoCost b1 b2 r r_cov ov_pen = b2 * b2 := by
  unfold betaUnionTwoCost betaScaleCost minInt
  have hnot2 : ¬ (r > b2 * r_cov) := Int.not_lt.mpr houter
  simp only [hov, hnot2, ↓reduceIte, Int.add_zero]
  have hnotle : ¬ (b1 * b1 + ov_pen ≤ b2 * b2) := Int.not_le.mpr hpen
  simp only [hnotle, ↓reduceIte]

/-! ### Bellman Dynamic Programming Optimality for Appendix F Partitioning -/

/-- Exact Bellman step minimizing `prev m + segCost m n` over all splits `m ∈ [0..n]`. -/
def bellmanMinPrefix (prev : Nat → Int) (segCost : Nat → Nat → Int) (n : Nat) : Nat → Int
  | 0 => prev 0 + segCost 0 n
  | m + 1 => minInt (bellmanMinPrefix prev segCost n m) (prev (m + 1) + segCost (m + 1) n)

def bellmanStep (prev : Nat → Int) (segCost : Nat → Nat → Int) (n : Nat) : Int :=
  bellmanMinPrefix prev segCost n n

/-- Exact `k`-segment Bellman DP table `dp(k, n)`. -/
def betaDP (segCost : Nat → Nat → Int) : Nat → Nat → Int
  | 0, n => segCost 0 n
  | k + 1, n => bellmanStep (betaDP segCost k) segCost n

/-- Theorem 16: Bellman prefix minimum dominates every split `m ≤ hi`. -/
theorem bellmanMinPrefix_le (prev : Nat → Int) (segCost : Nat → Nat → Int) (n hi m : Nat)
    (hm : m ≤ hi) :
    bellmanMinPrefix prev segCost n hi ≤ prev m + segCost m n := by
  induction hi with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact Int.le_refl _
  | succ hi' ih =>
    simp only [bellmanMinPrefix]
    if heq : m = hi' + 1 then
      subst heq
      exact minInt_le_right _ _
    else
      have hlt : m < hi' + 1 := Nat.lt_of_le_of_ne hm heq
      exact Int.le_trans (minInt_le_left _ _) (ih (Nat.le_of_lt_succ hlt))

/-- Theorem 17: Bellman DP transition inequality `dp(k+1, n) ≤ dp(k, m) + segCost m n` for all `m ≤ n`. -/
theorem betaDP_step_le_split (segCost : Nat → Nat → Int) (k m n : Nat) (hm : m ≤ n) :
    betaDP segCost (k + 1) n ≤ betaDP segCost k m + segCost m n :=
  bellmanMinPrefix_le (betaDP segCost k) segCost n n m hm

/-- Theorem 18: Monotonicity in scale budget: adding a scale never increases distortion when `segCost n n = 0`. -/
theorem betaDP_monotone_in_scales (segCost : Nat → Nat → Int) (hzero : ∀ n : Nat, segCost n n = 0)
    (k n : Nat) :
    betaDP segCost (k + 1) n ≤ betaDP segCost k n := by
  have h := betaDP_step_le_split segCost k n n (Nat.le_refl n)
  rw [hzero n, Int.add_zero] at h
  exact h

/-- Theorem 19: Nonnegativity of Bellman DP table under nonnegative segment costs. -/
theorem betaDP_nonneg (segCost : Nat → Nat → Int) (hnn : ∀ i j : Nat, 0 ≤ segCost i j)
    (k n : Nat) :
    0 ≤ betaDP segCost k n := by
  induction k generalizing n with
  | zero => exact hnn 0 n
  | succ k ih =>
    unfold betaDP bellmanStep
    have hpre : ∀ hi : Nat, 0 ≤ bellmanMinPrefix (betaDP segCost k) segCost n hi := by
      intro hi
      induction hi with
      | zero =>
        simp only [bellmanMinPrefix]
        exact Int.add_nonneg (ih 0) (hnn 0 n)
      | succ hi' ih2 =>
        simp only [bellmanMinPrefix, minInt]
        split
        · exact ih2
        · exact Int.add_nonneg (ih (hi' + 1)) (hnn (hi' + 1) n)
    exact hpre n

/-- Inductive specification of all valid `(k+1)`-segment monotone partitions ending at `n`. -/
inductive ValidPartition (segCost : Nat → Nat → Int) : Nat → Nat → Int → Prop
  | single (n : Nat) : ValidPartition segCost 0 n (segCost 0 n)
  | extend (k m n : Nat) (c : Int) (hm : m ≤ n)
      (hprev : ValidPartition segCost k m c) :
      ValidPartition segCost (k + 1) n (c + segCost m n)

/-- Theorem 20: Global Bellman optimality: `betaDP segCost k n ≤ cost` for EVERY `ValidPartition`. -/
theorem betaDP_le_any_valid_partition (segCost : Nat → Nat → Int)
    {k n : Nat} {cost : Int} (hp : ValidPartition segCost k n cost) :
    betaDP segCost k n ≤ cost := by
  induction hp with
  | single n => exact Int.le_refl _
  | extend k m n c hm _ ih =>
    exact Int.le_trans (betaDP_step_le_split segCost k m n hm)
      (Int.add_le_add_right ih (segCost m n))

end PolarNestQuant.QALDLQ
