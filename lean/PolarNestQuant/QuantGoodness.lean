/-
  PolarNestQuant.QuantGoodness — Exact Cleared-Denominator Normalized Second Moment (NSM)
  Hierarchy (`1/(2πe) < 5855/100000 < G(E_8) = 929/12960 < 76603/1000000 < G(D_4) = 13√2/240
  < 76604/1000000 < G(Z) = 1/12`, `>= 13%` E_8 MSE reduction over Z) and arXiv:2405.04051
  Theorem 4 Finite-Blocklength Polar Lattice NSM Dominance.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx, 0 native_decide).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import Vendor.ConstellationCoreSingle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarNestQuant.QuantGoodness

open ConstellationCore

/-! ### Exact Cleared-Denominator Rational NSM Constants -/

/-- Rational upper bound on the Rogers-Zador sphere limit `1/(2πe) ≈ 0.05854983 < 5855/100000`. -/
def gRogersUpper : RatQ := ⟨5855, 100000, by decide⟩

/-- Exact NSM of the Gosset lattice `E_8` (`G(E_8) = 929 / 12960 ≈ 0.07168210`). -/
def gE8 : RatQ := ⟨929, 12960, by decide⟩

/-- Tight lower rational bracket for `G(D_4) = 13√2 / 240 ≈ 0.07660323`. -/
def gD4Lower : RatQ := ⟨76603, 1000000, by decide⟩

/-- Tight upper rational bracket for `G(D_4) = 13√2 / 240 ≈ 0.07660323`. -/
def gD4Upper : RatQ := ⟨76604, 1000000, by decide⟩

/-- Exact rational square `G(D_4)^2 = (13√2 / 240)^2 = 169 / 28800` (`28800 * G(D_4)^2 = 169`). -/
def gD4Sq : RatQ := ⟨169, 28800, by decide⟩

/-- Exact NSM of the scalar integer lattice `Z` (`G(Z) = 1 / 12 ≈ 0.08333333`). -/
def gZ : RatQ := ⟨1, 12, by decide⟩

/-- Executable checker for the NSM strict ordering certificate. -/
def checkNSMHierarchy : Bool :=
  RatQ.bltRat gRogersUpper gE8 &&
  RatQ.bltRat gE8 gD4Lower &&
  RatQ.bltRat (RatQ.sq gD4Lower) gD4Sq &&
  RatQ.bltRat gD4Sq (RatQ.sq gD4Upper) &&
  RatQ.bltRat gD4Upper gZ

/-- Executable checker for Theorem 4 finite-blocklength polar NSM dominance over `E_8`. -/
def checkPolarBeatsE8 (gPolar : RatQ) : Bool :=
  RatQ.bltRat gPolar gE8

/-! ### Exact Rational NSM Ordering & `G(D_4) = 13√2 / 240` Square-Bracket Theorems -/

/-- Theorem 1: `5855/100000 < G(E_8) = 929/12960`. -/
theorem gRogers_lt_gE8 : RatQ.lt gRogersUpper gE8 := by
  decide

/-- Theorem 2: `G(E_8) = 929/12960 < 76603/1000000`. -/
theorem gE8_lt_gD4Lower : RatQ.lt gE8 gD4Lower := by
  decide

/-- Theorem 3: Exact integer square lower bracket `28800 * (76603/1000000)^2 < 169`. -/
theorem gD4Lower_sq_lt_gD4Sq : RatQ.lt (RatQ.sq gD4Lower) gD4Sq := by
  decide

/-- Theorem 4: Exact integer square upper bracket `169 < 28800 * (76604/1000000)^2`. -/
theorem gD4Sq_lt_gD4Upper_sq : RatQ.lt gD4Sq (RatQ.sq gD4Upper) := by
  decide

/-- Theorem 5: `76604/1000000 < G(Z) = 1/12`. -/
theorem gD4Upper_lt_gZ : RatQ.lt gD4Upper gZ := by
  decide

/-- Theorem 6: Direct exact square separation `G(E_8)^2 < G(D_4)^2 = 169/28800`. -/
theorem gE8_sq_lt_gD4Sq : RatQ.lt (RatQ.sq gE8) gD4Sq := by
  decide

/-- Theorem 7: Direct exact square separation `G(D_4)^2 = 169/28800 < G(Z)^2 = 1/144`. -/
theorem gD4Sq_lt_gZ_sq : RatQ.lt gD4Sq (RatQ.sq gZ) := by
  decide

private theorem int_lt_of_sq_lt_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a * a < b * b) : a < b := by
  if hlt : a < b then
    exact hlt
  else
    have hge : b ≤ a := Int.le_of_not_gt hlt
    have hsq_ge : b * b ≤ a * a :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hge hb)
        (Int.mul_le_mul_of_nonneg_right hge ha)
    exact False.elim (Int.not_lt.mpr hsq_ge hsq)

/-- Theorem 8: Dedekind lower-cut soundness: every positive rational `q` with `28800 * q^2 ≥ 169` satisfies `76603/1000000 < q`. -/
theorem gD4_dedekind_lower_cut (q : RatQ) (hq : RatQ.lt RatQ.zero q)
    (hge : RatQ.le gD4Sq (RatQ.sq q)) :
    RatQ.lt gD4Lower q := by
  have hsq : RatQ.lt (RatQ.sq gD4Lower) (RatQ.sq q) :=
    RatQ.lt_of_lt_of_le gD4Lower_sq_lt_gD4Sq hge
  have hqnum : 0 < q.num := RatQ.pos_num_of_zero_lt hq
  have hqden : (0 : Int) < (q.den : Int) := RatQ.den_int_pos q
  unfold RatQ.sq RatQ.lt RatQ.mul at hsq
  dsimp only [] at hsq
  unfold RatQ.lt
  rw [Int.natCast_mul, Int.natCast_mul] at hsq
  have ha : 0 ≤ gD4Lower.num * (q.den : Int) :=
    Int.mul_nonneg (by decide) (Int.le_of_lt hqden)
  have hb : 0 ≤ q.num * (gD4Lower.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt hqnum) (by decide)
  have e1 : (gD4Lower.num * (q.den : Int)) * (gD4Lower.num * (q.den : Int)) =
      gD4Lower.num * gD4Lower.num * ((q.den : Int) * (q.den : Int)) :=
    RatQ.int_mul4 gD4Lower.num (q.den : Int) gD4Lower.num (q.den : Int)
  have e2 : (q.num * (gD4Lower.den : Int)) * (q.num * (gD4Lower.den : Int)) =
      q.num * q.num * ((gD4Lower.den : Int) * (gD4Lower.den : Int)) :=
    RatQ.int_mul4 q.num (gD4Lower.den : Int) q.num (gD4Lower.den : Int)
  rw [← e1, ← e2] at hsq
  exact int_lt_of_sq_lt_of_nonneg ha hb hsq

/-- Theorem 9: Dedekind upper-cut soundness: every positive rational `q` with `28800 * q^2 ≤ 169` satisfies `q < 76604/1000000`. -/
theorem gD4_dedekind_upper_cut (q : RatQ) (hq : RatQ.lt RatQ.zero q)
    (hle : RatQ.le (RatQ.sq q) gD4Sq) :
    RatQ.lt q gD4Upper := by
  have hsq : RatQ.lt (RatQ.sq q) (RatQ.sq gD4Upper) :=
    RatQ.lt_of_le_of_lt hle gD4Sq_lt_gD4Upper_sq
  have hqnum : 0 < q.num := RatQ.pos_num_of_zero_lt hq
  have hqden : (0 : Int) < (q.den : Int) := RatQ.den_int_pos q
  unfold RatQ.sq RatQ.lt RatQ.mul at hsq
  dsimp only [] at hsq
  unfold RatQ.lt
  rw [Int.natCast_mul, Int.natCast_mul] at hsq
  have ha : 0 ≤ q.num * (gD4Upper.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt hqnum) (by decide)
  have hb : 0 ≤ gD4Upper.num * (q.den : Int) :=
    Int.mul_nonneg (by decide) (Int.le_of_lt hqden)
  have e1 : (q.num * (gD4Upper.den : Int)) * (q.num * (gD4Upper.den : Int)) =
      q.num * q.num * ((gD4Upper.den : Int) * (gD4Upper.den : Int)) :=
    RatQ.int_mul4 q.num (gD4Upper.den : Int) q.num (gD4Upper.den : Int)
  have e2 : (gD4Upper.num * (q.den : Int)) * (gD4Upper.num * (q.den : Int)) =
      gD4Upper.num * gD4Upper.num * ((q.den : Int) * (q.den : Int)) :=
    RatQ.int_mul4 gD4Upper.num (q.den : Int) gD4Upper.num (q.den : Int)
  rw [← e1, ← e2] at hsq
  exact int_lt_of_sq_lt_of_nonneg ha hb hsq

/-- Theorem 10: Complete strict NSM ordering certificate `5855/100000 < G(E_8) < 76603/1000000 < G(D_4) < 76604/1000000 < 1/12`. -/
theorem nsm_complete_strict_chain :
    RatQ.lt gRogersUpper gE8 ∧
    RatQ.lt gE8 gD4Lower ∧
    RatQ.lt (RatQ.sq gD4Lower) gD4Sq ∧
    RatQ.lt gD4Sq (RatQ.sq gD4Upper) ∧
    RatQ.lt gD4Upper gZ ∧
    RatQ.lt gE8 gZ :=
  ⟨gRogers_lt_gE8, gE8_lt_gD4Lower, gD4Lower_sq_lt_gD4Sq,
   gD4Sq_lt_gD4Upper_sq, gD4Upper_lt_gZ, by decide⟩

/-- Theorem 11: Exact `E_8` vs `Z` NSM reduction ratio `1080 * G(E_8) = 929 * G(Z)`. -/
theorem e8_vs_z_exact_ratio :
    RatQ.eqv (RatQ.mul (RatQ.ofInt 1080) gE8) (RatQ.mul (RatQ.ofInt 929) gZ) := by
  decide

/-- Theorem 12: `E_8` achieves `>= 13%` MSE reduction over scalar `Z` (`100 * G(E_8) ≤ 87 * G(Z)`). -/
theorem e8_mse_reduction_ge_13pct :
    RatQ.le (RatQ.mul (RatQ.ofInt 100) gE8) (RatQ.mul (RatQ.ofInt 87) gZ) := by
  decide

/-- Theorem 13: Sharper `E_8` reduction bound `> 13.9%` (`1000 * G(E_8) < 861 * G(Z)`). -/
theorem e8_mse_reduction_gt_13_9pct :
    RatQ.lt (RatQ.mul (RatQ.ofInt 1000) gE8) (RatQ.mul (RatQ.ofInt 861) gZ) := by
  decide

/-- Theorem 14: `D_4` achieves `> 8%` MSE reduction over scalar `Z` (`G(D_4) < 92/100 * G(Z)`). -/
theorem d4_mse_reduction_gt_8pct :
    RatQ.lt gD4Upper (RatQ.mul ⟨92, 100, by decide⟩ gZ) := by
  decide

/-! ### Part 2: `arXiv:2405.04051` Theorem 4 Finite-Blocklength Polar Lattice NSM Dominance -/

private theorem ratq_mul_lt_mul_of_pos_right {a b c : RatQ}
    (hab : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) := by
  have hcn : 0 < c.num := RatQ.pos_num_of_zero_lt hc
  have hcd : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  unfold RatQ.lt at hab
  unfold RatQ.lt RatQ.mul
  rw [Int.natCast_mul, Int.natCast_mul]
  have h1 := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hcn hcd)
  have hl : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 a.num c.num (b.den : Int) (c.den : Int)
  have hr : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 b.num c.num (a.den : Int) (c.den : Int)
  rw [hl, hr]; exact h1

private theorem ratq_lt_of_mul_lt_mul_pos_right {a b c : RatQ}
    (h : RatQ.lt (RatQ.mul a c) (RatQ.mul b c)) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt a b := by
  have hcn : 0 < c.num := RatQ.pos_num_of_zero_lt hc
  have hcd : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  unfold RatQ.lt RatQ.mul at h
  unfold RatQ.lt
  rw [Int.natCast_mul, Int.natCast_mul] at h
  have hl : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 a.num c.num (b.den : Int) (c.den : Int)
  have hr : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 b.num c.num (a.den : Int) (c.den : Int)
  rw [hl, hr] at h
  exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt (Int.mul_pos hcn hcd))

/-- Theorem 15: Theorem 4 (`arXiv:2405.04051`) finite-blocklength dominance over `E_8`:
    if `gPolar * (n + 2) ≤ n * factor * gRogersUpper` with `n ≥ 8` and `factor ≤ 6/5`, then `gPolar < G(E_8)`. -/
theorem thm4_polar_dominates_e8 (n : Nat) (hn : 8 ≤ n) (gPolar factor : RatQ)
    (hfac_ub : RatQ.le factor ⟨6, 5, by decide⟩)
    (hbound : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n + 2 : Int)))
                      (RatQ.mul (RatQ.ofInt (n : Int)) (RatQ.mul factor gRogersUpper))) :
    RatQ.lt gPolar gE8 := by
  have h65_lt : RatQ.lt (RatQ.mul ⟨6, 5, by decide⟩ gRogersUpper) gE8 := by decide
  have hfac_rz : RatQ.le (RatQ.mul factor gRogersUpper) (RatQ.mul ⟨6, 5, by decide⟩ gRogersUpper) :=
    RatQ.mul_le_mul_of_nonneg_right hfac_ub (by decide)
  have hfac_lt_e8 : RatQ.lt (RatQ.mul factor gRogersUpper) gE8 :=
    RatQ.lt_of_le_of_lt hfac_rz h65_lt
  have hn_pos_int : (0 : Int) < (n : Int) := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 8) hn)
  have hn_pos : RatQ.lt RatQ.zero (RatQ.ofInt (n : Int)) := by
    unfold RatQ.lt RatQ.zero RatQ.ofInt
    show (0 : Int) * 1 < (n : Int) * 1
    rw [Int.zero_mul, Int.mul_one]; exact hn_pos_int
  have hnp2_pos : RatQ.lt RatQ.zero (RatQ.ofInt (n + 2 : Int)) := by
    unfold RatQ.lt RatQ.zero RatQ.ofInt
    show (0 : Int) * 1 < ((n : Int) + 2) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.lt_trans hn_pos_int (Int.lt_add_of_pos_right (n : Int) (by decide : (0 : Int) < 2))
  have h1 : RatQ.lt (RatQ.mul (RatQ.mul factor gRogersUpper) (RatQ.ofInt (n : Int)))
                    (RatQ.mul gE8 (RatQ.ofInt (n : Int))) :=
    ratq_mul_lt_mul_of_pos_right hfac_lt_e8 hn_pos
  have hcomm : RatQ.eqv (RatQ.mul (RatQ.ofInt (n : Int)) (RatQ.mul factor gRogersUpper))
                        (RatQ.mul (RatQ.mul factor gRogersUpper) (RatQ.ofInt (n : Int))) :=
    RatQ.mul_comm_eqv _ _
  have h2 : RatQ.lt (RatQ.mul gPolar (RatQ.ofInt (n + 2 : Int)))
                    (RatQ.mul gE8 (RatQ.ofInt (n : Int))) :=
    RatQ.lt_of_le_of_lt (RatQ.le_trans hbound (RatQ.le_of_eqv hcomm)) h1
  have h3 : RatQ.le (RatQ.mul gE8 (RatQ.ofInt (n : Int)))
                    (RatQ.mul gE8 (RatQ.ofInt (n + 2 : Int))) := by
    apply RatQ.mul_le_mul_of_nonneg_left _ (by decide)
    unfold RatQ.le RatQ.ofInt
    show (n : Int) * 1 ≤ ((n : Int) + 2) * 1
    rw [Int.mul_one, Int.mul_one]
    exact Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 2)
  have h4 := RatQ.lt_of_lt_of_le h2 h3
  exact ratq_lt_of_mul_lt_mul_pos_right h4 hnp2_pos

private theorem nat_linear_lt (n c0 a b : Nat) (hn : c0 ≤ n)
    (hstep : a < b) (hbase : (c0 + 2) * a < c0 * b) :
    ((n : Int) + 2) * (a : Int) < (n : Int) * (b : Int) := by
  have hdiff : n = c0 + (n - c0) := (Nat.add_sub_of_le hn).symm
  have hnat : (n + 2) * a < n * b := by
    rw [hdiff]
    have h1 : (c0 + (n - c0) + 2) * a = (c0 + 2) * a + (n - c0) * a := by
      rw [Nat.add_right_comm c0 (n - c0) 2, Nat.add_mul]
    have h2 : (c0 + (n - c0)) * b = c0 * b + (n - c0) * b := Nat.add_mul c0 (n - c0) b
    rw [h1, h2]
    exact Nat.add_lt_add_of_lt_of_le hbase (Nat.mul_le_mul_left (n - c0) (Nat.le_of_lt hstep))
  have hcast := Int.ofNat_lt.mpr hnat
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add] at hcast
  exact hcast

/-- Theorem 16: Theorem 4 finite-blocklength `(n+2)/n` penalty dominance over `E_8` for `n ≥ 16` (`factor ≤ 21/20`). -/
theorem thm4_finite_blocklength_overhead_beats_e8 (n : Nat) (hn : 16 ≤ n) (gPolar factor : RatQ)
    (hfac_ub : RatQ.le factor ⟨21, 20, by decide⟩)
    (hbound : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n : Int)))
                      (RatQ.mul (RatQ.ofInt (n + 2 : Int)) (RatQ.mul factor gRogersUpper))) :
    RatQ.lt gPolar gE8 := by
  have hfac_rz : RatQ.le (RatQ.mul factor gRogersUpper) (RatQ.mul ⟨21, 20, by decide⟩ gRogersUpper) :=
    RatQ.mul_le_mul_of_nonneg_right hfac_ub (by decide)
  have hnp2_nonneg : RatQ.le RatQ.zero (RatQ.ofInt (n + 2 : Int)) := by
    unfold RatQ.le RatQ.zero RatQ.ofInt
    show (0 : Int) * 1 ≤ ((n : Int) + 2) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.add_nonneg (Int.natCast_nonneg n) (by decide)
  have hstep1 : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n : Int)))
                        (RatQ.mul (RatQ.ofInt (n + 2 : Int)) (RatQ.mul ⟨21, 20, by decide⟩ gRogersUpper)) :=
    RatQ.le_trans hbound (RatQ.mul_le_mul_of_nonneg_left hfac_rz hnp2_nonneg)
  unfold RatQ.le RatQ.mul RatQ.ofInt gRogersUpper at hstep1
  unfold RatQ.lt gE8
  simp only [Nat.mul_one, Nat.one_mul] at hstep1
  have hgd : (0 : Int) < (gPolar.den : Int) := RatQ.den_int_pos gPolar
  have h1c : gPolar.num * (n : Int) * (2000000 : Int) ≤
      ((n : Int) + 2) * (122955 : Int) * (gPolar.den : Int) := hstep1
  have hkey0 : ((n : Int) + 2) * ((122955 * 12960 : Nat) : Int) <
      (n : Int) * ((929 * 2000000 : Nat) : Int) :=
    nat_linear_lt n 16 (122955 * 12960) (929 * 2000000) hn (by decide) (by decide)
  have hkey : ((n : Int) + 2) * 122955 * 12960 < 929 * (n : Int) * 2000000 := by
    rw [Int.mul_assoc ((n : Int) + 2) 122955 12960,
        Int.mul_comm 929 (n : Int), Int.mul_assoc (n : Int) 929 2000000]
    exact hkey0
  have h1 := Int.mul_le_mul_of_nonneg_right h1c (by decide : (0 : Int) ≤ 12960)
  have h2 := Int.mul_lt_mul_of_pos_right hkey hgd
  have ha : gPolar.num * (n : Int) * 2000000 * 12960 =
      (gPolar.num * 12960) * ((n : Int) * 2000000) := by
    rw [Int.mul_assoc gPolar.num (n : Int) 2000000,
        Int.mul_right_comm gPolar.num ((n : Int) * 2000000) 12960]
  have hb : ((n : Int) + 2) * 122955 * (gPolar.den : Int) * 12960 =
      ((n : Int) + 2) * 122955 * 12960 * (gPolar.den : Int) := by
    rw [Int.mul_right_comm (((n : Int) + 2) * 122955) (gPolar.den : Int) 12960]
  have hc : 929 * (n : Int) * 2000000 * (gPolar.den : Int) =
      (929 * (gPolar.den : Int)) * ((n : Int) * 2000000) := by
    rw [Int.mul_assoc 929 (n : Int) 2000000,
        Int.mul_right_comm 929 ((n : Int) * 2000000) (gPolar.den : Int)]
  rw [ha, hb] at h1
  rw [hc] at h2
  have hlt := Int.lt_of_le_of_lt h1 h2
  have hpos_fac : (0 : Int) ≤ (n : Int) * 2000000 :=
    Int.mul_nonneg (Int.natCast_nonneg n) (by decide)
  exact Int.lt_of_mul_lt_mul_right hlt hpos_fac

/-- Theorem 17: Theorem 4 finite-blocklength dominance over scalar `Z` for all `n ≥ 8` (`factor ≤ 11/10`). -/
theorem thm4_finite_blocklength_beats_z (n : Nat) (hn : 8 ≤ n) (gPolar factor : RatQ)
    (hfac_ub : RatQ.le factor ⟨11, 10, by decide⟩)
    (hbound : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n : Int)))
                      (RatQ.mul (RatQ.ofInt (n + 2 : Int)) (RatQ.mul factor gRogersUpper))) :
    RatQ.lt gPolar gZ := by
  have hfac_rz : RatQ.le (RatQ.mul factor gRogersUpper) (RatQ.mul ⟨11, 10, by decide⟩ gRogersUpper) :=
    RatQ.mul_le_mul_of_nonneg_right hfac_ub (by decide)
  have hnp2_nonneg : RatQ.le RatQ.zero (RatQ.ofInt (n + 2 : Int)) := by
    unfold RatQ.le RatQ.zero RatQ.ofInt
    show (0 : Int) * 1 ≤ ((n : Int) + 2) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.add_nonneg (Int.natCast_nonneg n) (by decide)
  have hstep1 : RatQ.le (RatQ.mul gPolar (RatQ.ofInt (n : Int)))
                        (RatQ.mul (RatQ.ofInt (n + 2 : Int)) (RatQ.mul ⟨11, 10, by decide⟩ gRogersUpper)) :=
    RatQ.le_trans hbound (RatQ.mul_le_mul_of_nonneg_left hfac_rz hnp2_nonneg)
  unfold RatQ.le RatQ.mul RatQ.ofInt gRogersUpper at hstep1
  unfold RatQ.lt gZ
  simp only [Nat.mul_one, Nat.one_mul] at hstep1
  have hgd : (0 : Int) < (gPolar.den : Int) := RatQ.den_int_pos gPolar
  have h1c : gPolar.num * (n : Int) * (1000000 : Int) ≤
      ((n : Int) + 2) * (64405 : Int) * (gPolar.den : Int) := hstep1
  have hkey0 : ((n : Int) + 2) * ((64405 * 12 : Nat) : Int) <
      (n : Int) * ((1 * 1000000 : Nat) : Int) :=
    nat_linear_lt n 8 (64405 * 12) (1 * 1000000) hn (by decide) (by decide)
  have hkey : ((n : Int) + 2) * 64405 * 12 < 1 * (n : Int) * 1000000 := by
    rw [Int.mul_assoc ((n : Int) + 2) 64405 12,
        Int.mul_comm 1 (n : Int), Int.mul_assoc (n : Int) 1 1000000]
    exact hkey0
  have h1 := Int.mul_le_mul_of_nonneg_right h1c (by decide : (0 : Int) ≤ 12)
  have h2 := Int.mul_lt_mul_of_pos_right hkey hgd
  have ha : gPolar.num * (n : Int) * 1000000 * 12 =
      (gPolar.num * 12) * ((n : Int) * 1000000) := by
    rw [Int.mul_assoc gPolar.num (n : Int) 1000000,
        Int.mul_right_comm gPolar.num ((n : Int) * 1000000) 12]
  have hb : ((n : Int) + 2) * 64405 * (gPolar.den : Int) * 12 =
      ((n : Int) + 2) * 64405 * 12 * (gPolar.den : Int) := by
    rw [Int.mul_right_comm (((n : Int) + 2) * 64405) (gPolar.den : Int) 12]
  have hc : 1 * (n : Int) * 1000000 * (gPolar.den : Int) =
      (1 * (gPolar.den : Int)) * ((n : Int) * 1000000) := by
    rw [Int.one_mul, Int.one_mul, Int.mul_comm ((n : Int) * 1000000) (gPolar.den : Int)]
  rw [ha, hb] at h1
  rw [hc] at h2
  have hlt := Int.lt_of_le_of_lt h1 h2
  have hpos_fac : (0 : Int) ≤ (n : Int) * 1000000 :=
    Int.mul_nonneg (Int.natCast_nonneg n) (by decide)
  exact Int.lt_of_mul_lt_mul_right hlt hpos_fac

/-- Theorem 18: Executable NSM hierarchy checker soundness (`checkNSMHierarchy = true`). -/
theorem checkNSMHierarchy_eq_true : checkNSMHierarchy = true := by
  decide

end PolarNestQuant.QuantGoodness
