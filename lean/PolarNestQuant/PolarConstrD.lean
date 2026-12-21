/-
  PolarNestQuant.PolarConstrD — Polar Lattice Binary Partition Chain (arXiv:2405.04051),
  Construction-D Additive Lattice Closure Under Carry Propagation (`a & b ∈ C_1`),
  Exact Log2-Determinant `2N - (k0 + k1)`, and Exact `RatQ` Arikan Channel Polarization
  Conservation (`I^- + I^+ = 2I`) & Bhattacharyya Bounds (`Z^+ = Z^2`, `Z^- ≤ 2Z - Z^2`).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx, 0 native_decide).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import Vendor.ConstellationCoreSingle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarNestQuant.PolarConstrD

open ConstellationCore

/-! ### Part 1: Binary Partition Chain `Z / 2Z / 4Z` & Exact Carry Propagation -/

def bit0 (x : Int) : Int := x % 2

def bit1 (x : Int) : Int := (x / 2) % 2

def topQ (x : Int) : Int := x / 4

def xorBit (a b : Int) : Int := (a + b) % 2

def andBit (a b : Int) : Int := a * b

private theorem int_emod2_eq_zero_or_one (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by
  have h1 := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  cases h : x % 2 with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ m =>
      cases m with
      | zero => exact Or.inr rfl
      | succ k =>
        rw [h] at h2
        exact False.elim (Int.not_lt.mpr
          (Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) h2)
  | negSucc n =>
    rw [h] at h1
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) h1)

private theorem int_decomp_2_2 (x : Int) :
    x = x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 2) / 2) := by
  have h1 := Int.mul_ediv_add_emod x 2
  have h2 := Int.mul_ediv_add_emod (x / 2) 2
  have ha : 2 * (2 * ((x / 2) / 2) + (x / 2) % 2) = 4 * ((x / 2) / 2) + 2 * ((x / 2) % 2) := by
    rw [Int.mul_add, ← Int.mul_assoc]; rfl
  have hx : 4 * ((x / 2) / 2) + 2 * ((x / 2) % 2) + x % 2 = x := by
    rw [← ha, h2]; exact h1
  have hre : 4 * ((x / 2) / 2) + 2 * ((x / 2) % 2) + x % 2 =
      x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 2) / 2) := by
    rw [Int.add_comm (4 * ((x / 2) / 2) + 2 * ((x / 2) % 2)) (x % 2)]
    rw [Int.add_comm (4 * ((x / 2) / 2)) (2 * ((x / 2) % 2)), ← Int.add_assoc]
  exact hx.symm.trans hre

private theorem int_ediv_4_eq (x : Int) : x / 4 = (x / 2) / 2 := by
  have hb0 := int_emod2_eq_zero_or_one x
  have hb1 := int_emod2_eq_zero_or_one (x / 2)
  have h4 := int_decomp_2_2 x
  have hdiv : (x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 2) / 2)) / 4 =
      (x % 2 + 2 * ((x / 2) % 2)) / 4 + (x / 2) / 2 :=
    Int.add_mul_ediv_left _ _ (by decide : (4 : Int) ≠ 0)
  have hrem0 : (x % 2 + 2 * ((x / 2) % 2)) / 4 = 0 := by
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1' | h1' <;> rw [h0, h1'] <;> decide
  rw [hrem0, Int.zero_add] at hdiv
  rw [← h4] at hdiv
  exact hdiv

/-- Theorem 1: Exact unique binary partition decomposition `x = bit0(x) + 2*bit1(x) + 4*topQ(x)`. -/
theorem binary_decomp_exact (x : Int) :
    x = bit0 x + 2 * bit1 x + 4 * topQ x ∧
    (bit0 x = 0 ∨ bit0 x = 1) ∧ (bit1 x = 0 ∨ bit1 x = 1) := by
  unfold bit0 bit1 topQ
  refine ⟨?_, int_emod2_eq_zero_or_one x, int_emod2_eq_zero_or_one (x / 2)⟩
  rw [int_ediv_4_eq]
  exact int_decomp_2_2 x

private theorem add_bits_const (c k z : Int) :
    (c + 2 * k + 4 * z) % 2 = c % 2 ∧
    ((c + 2 * k + 4 * z) / 2) % 2 = (c / 2 + k) % 2 := by
  have hfac : c + 2 * k + 4 * z = c + 2 * (k + 2 * z) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.add_assoc]; rfl
  rw [hfac]
  refine ⟨Int.add_mul_emod_self_left c 2 (k + 2 * z), ?_⟩
  rw [Int.add_mul_ediv_left c (k + 2 * z) (by decide : (2 : Int) ≠ 0)]
  rw [← Int.add_assoc, Int.add_mul_emod_self_left]

/-- Theorem 2: Binary partition addition carry law: `bit0(x+y) = a ⊕ b` and `bit1(x+y) = (u + v + a*b) mod 2`. -/
theorem binary_add_carry_law (a b u v z1 z2 : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (_hu : u = 0 ∨ u = 1) (_hv : v = 0 ∨ v = 1) :
    let x := a + 2 * u + 4 * z1
    let y := b + 2 * v + 4 * z2
    bit0 (x + y) = xorBit a b ∧
    bit1 (x + y) = (u + v + andBit a b) % 2 := by
  dsimp only []
  unfold bit0 bit1 xorBit andBit
  have hre : a + 2 * u + 4 * z1 + (b + 2 * v + 4 * z2) =
      (a + b) + 2 * (u + v) + 4 * (z1 + z2) := by
    rw [Int.mul_add 2 u v, Int.mul_add 4 z1 z2]
    rw [Int.add_assoc (a + 2 * u) (4 * z1), Int.add_left_comm (4 * z1) (b + 2 * v) (4 * z2)]
    rw [← Int.add_assoc (a + 2 * u) (b + 2 * v), Int.add_assoc a (2 * u) (b + 2 * v)]
    rw [Int.add_left_comm (2 * u) b (2 * v), ← Int.add_assoc a b (2 * u + 2 * v)]
  rw [hre]
  have ⟨h0, h1⟩ := add_bits_const (a + b) (u + v) (z1 + z2)
  refine ⟨h0, ?_⟩
  rw [h1]
  have hcarry : (a + b) / 2 = a * b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  rw [hcarry, Int.add_comm (a * b) (u + v)]

/-- Theorem 3: Binary partition negation law: `bit0(-x) = a` and `bit1(-x) = (a + u) mod 2`. -/
theorem binary_neg_law (a u z : Int)
    (ha : a = 0 ∨ a = 1) (hu : u = 0 ∨ u = 1) :
    let x := a + 2 * u + 4 * z
    bit0 (-x) = a ∧ bit1 (-x) = (a + u) % 2 := by
  dsimp only []
  unfold bit0 bit1
  have hre : -(a + 2 * u + 4 * z) = (-a) + 2 * (-u) + 4 * (-z) := by
    rw [Int.neg_add, Int.neg_add, Int.mul_neg, Int.mul_neg]
  rw [hre]
  have ⟨h0, h1⟩ := add_bits_const (-a) (-u) (-z)
  rw [h0, h1]
  rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> decide

/-- Theorem 4: Coordinate-free binary addition law directly on arbitrary integers `x, y`. -/
theorem int_add_bits (x y : Int) :
    bit0 (x + y) = xorBit (bit0 x) (bit0 y) ∧
    bit1 (x + y) = (bit1 x + bit1 y + andBit (bit0 x) (bit0 y)) % 2 := by
  have ⟨hx, ha, hu⟩ := binary_decomp_exact x
  have ⟨hy, hb, hv⟩ := binary_decomp_exact y
  have h := binary_add_carry_law (bit0 x) (bit0 y) (bit1 x) (bit1 y) (topQ x) (topQ y) ha hb hu hv
  rw [← hx, ← hy] at h
  exact h

/-- Theorem 5: Coordinate-free binary negation law directly on arbitrary integer `x`. -/
theorem int_neg_bits (x : Int) :
    bit0 (-x) = bit0 x ∧ bit1 (-x) = xorBit (bit0 x) (bit1 x) := by
  have ⟨hx, ha, hu⟩ := binary_decomp_exact x
  have h := binary_neg_law (bit0 x) (bit1 x) (topQ x) ha hu
  rw [← hx] at h
  exact h

/-! ### Part 2: Two-Level Construction-D Lattice Closure Over `Z^n` -/

abbrev VecN (n : Nat) := Fin n → Int

def vecZero (n : Nat) : VecN n := fun _ => 0

def vecAdd {n : Nat} (x y : VecN n) : VecN n := fun i => x i + y i

def vecNeg {n : Nat} (x : VecN n) : VecN n := fun i => -(x i)

def vecSub {n : Nat} (x y : VecN n) : VecN n := fun i => x i - y i

def vecBit0 {n : Nat} (x : VecN n) : VecN n := fun i => bit0 (x i)

def vecBit1 {n : Nat} (x : VecN n) : VecN n := fun i => bit1 (x i)

def vecXor {n : Nat} (a b : VecN n) : VecN n := fun i => xorBit (a i) (b i)

def vecAnd {n : Nat} (a b : VecN n) : VecN n := fun i => andBit (a i) (b i)

/-- Linear binary code `C ⊆ {0,1}^n` closed under `0` and coordinatewise XOR. -/
structure LinearBinaryCode (n : Nat) where
  mem : VecN n → Prop
  zero_mem : mem (vecZero n)
  xor_closed : ∀ a b : VecN n, mem a → mem b → mem (vecXor a b)

/-- Construction-D lattice `Λ_D(C0, C1) = { x ∈ Z^n : bit0(x) ∈ C0 ∧ bit1(x) ∈ C1 }`. -/
def inConstrD {n : Nat} (C0 C1 : LinearBinaryCode n) (x : VecN n) : Prop :=
  C0.mem (vecBit0 x) ∧ C1.mem (vecBit1 x)

/-- Theorem 6: `0 ∈ Λ_D(C0, C1)`. -/
theorem constrD_zero_mem {n : Nat} (C0 C1 : LinearBinaryCode n) :
    inConstrD C0 C1 (vecZero n) := by
  refine ⟨?_, ?_⟩
  · have h : vecBit0 (vecZero n) = vecZero n := by funext i; rfl
    rw [h]; exact C0.zero_mem
  · have h : vecBit1 (vecZero n) = vecZero n := by funext i; rfl
    rw [h]; exact C1.zero_mem

/-- Theorem 7: Construction-D additive lattice closure under carry propagation (`a & b ∈ C_1`). -/
theorem constrD_add_closed {n : Nat} (C0 C1 : LinearBinaryCode n)
    (hcarry : ∀ a b : VecN n, C0.mem a → C0.mem b → C1.mem (vecAnd a b))
    (x y : VecN n) (hx : inConstrD C0 C1 x) (hy : inConstrD C0 C1 y) :
    inConstrD C0 C1 (vecAdd x y) := by
  refine ⟨?_, ?_⟩
  · have hb0 : vecBit0 (vecAdd x y) = vecXor (vecBit0 x) (vecBit0 y) := by
      funext i; exact (int_add_bits (x i) (y i)).1
    rw [hb0]
    exact C0.xor_closed _ _ hx.1 hy.1
  · have hcar : C1.mem (vecAnd (vecBit0 x) (vecBit0 y)) := hcarry _ _ hx.1 hy.1
    have hsum1 : C1.mem (vecXor (vecXor (vecBit1 x) (vecBit1 y)) (vecAnd (vecBit0 x) (vecBit0 y))) :=
      C1.xor_closed _ _ (C1.xor_closed _ _ hx.2 hy.2) hcar
    have hb1 : vecBit1 (vecAdd x y) =
        vecXor (vecXor (vecBit1 x) (vecBit1 y)) (vecAnd (vecBit0 x) (vecBit0 y)) := by
      funext i
      have h1 := (int_add_bits (x i) (y i)).2
      simp only [vecBit1, vecAdd, vecXor, vecAnd, vecBit0, xorBit, andBit] at h1 ⊢
      rw [h1, Int.add_emod (bit1 (x i) + bit1 (y i)) (bit0 (x i) * bit0 (y i)) 2]
      rw [Int.add_emod ((bit1 (x i) + bit1 (y i)) % 2) (bit0 (x i) * bit0 (y i)) 2]
      rw [Int.emod_emod]
    rw [hb1]
    exact hsum1

/-- Theorem 8: Construction-D negation closure under nesting `C_0 ⊆ C_1`. -/
theorem constrD_neg_closed {n : Nat} (C0 C1 : LinearBinaryCode n)
    (hnest : ∀ a : VecN n, C0.mem a → C1.mem a)
    (x : VecN n) (hx : inConstrD C0 C1 x) :
    inConstrD C0 C1 (vecNeg x) := by
  refine ⟨?_, ?_⟩
  · have hb0 : vecBit0 (vecNeg x) = vecBit0 x := by
      funext i; exact (int_neg_bits (x i)).1
    rw [hb0]; exact hx.1
  · have hb1 : vecBit1 (vecNeg x) = vecXor (vecBit0 x) (vecBit1 x) := by
      funext i; exact (int_neg_bits (x i)).2
    rw [hb1]
    exact C1.xor_closed _ _ (hnest _ hx.1) hx.2

/-- Theorem 9: Construction-D full subgroup (subtraction) closure. -/
theorem constrD_sub_closed {n : Nat} (C0 C1 : LinearBinaryCode n)
    (hnest : ∀ a : VecN n, C0.mem a → C1.mem a)
    (hcarry : ∀ a b : VecN n, C0.mem a → C0.mem b → C1.mem (vecAnd a b))
    (x y : VecN n) (hx : inConstrD C0 C1 x) (hy : inConstrD C0 C1 y) :
    inConstrD C0 C1 (vecSub x y) := by
  have heq : vecSub x y = vecAdd x (vecNeg y) := by
    funext i; exact Int.sub_eq_add_neg
  rw [heq]
  exact constrD_add_closed C0 C1 hcarry x (vecNeg y) hx (constrD_neg_closed C0 C1 hnest y hy)

/-- Theorem 10: Bottom-lattice nesting `4 Z^n ⊆ Λ_D(C0, C1)`. -/
theorem constrD_contains_4Z {n : Nat} (C0 C1 : LinearBinaryCode n) (z : VecN n) :
    inConstrD C0 C1 (fun i => 4 * z i) := by
  refine ⟨?_, ?_⟩
  · have hb0 : vecBit0 (fun i => 4 * z i) = vecZero n := by
      funext i
      simp only [vecBit0, vecZero, bit0]
      have h42 : (4 : Int) * z i = 2 * (2 * z i) := by rw [← Int.mul_assoc]; rfl
      rw [h42, Int.mul_emod_right]
    rw [hb0]; exact C0.zero_mem
  · have hb1 : vecBit1 (fun i => 4 * z i) = vecZero n := by
      funext i
      simp only [vecBit1, vecZero, bit1]
      have h42 : (4 : Int) * z i = 2 * (2 * z i) := by rw [← Int.mul_assoc]; rfl
      rw [h42, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0), Int.mul_emod_right]
    rw [hb1]; exact C1.zero_mem

/-- Theorem 11: Code nesting implies lattice nesting `C0 ⊆ C0' ∧ C1 ⊆ C1' → Λ_D(C0,C1) ⊆ Λ_D(C0',C1')`. -/
theorem constrD_monotone_in_codes {n : Nat} (C0 C1 C0' C1' : LinearBinaryCode n)
    (h0 : ∀ a, C0.mem a → C0'.mem a) (h1 : ∀ a, C1.mem a → C1'.mem a)
    (x : VecN n) (hx : inConstrD C0 C1 x) :
    inConstrD C0' C1' x :=
  ⟨h0 _ hx.1, h1 _ hx.2⟩

/-! ### Part 3: Exact Log2-Determinant `2N - (k0 + k1)` & Nested Volume Bounds -/

def log2DetConstrD (n k0 k1 : Nat) : Nat := 2 * n - (k0 + k1)

/-- Theorem 12: Log2-determinant upper bound `log2Det ≤ 2N` (bottom lattice `4 Z^N`). -/
theorem log2Det_le_bottom (n k0 k1 : Nat) : log2DetConstrD n k0 k1 ≤ 2 * n :=
  Nat.sub_le (2 * n) (k0 + k1)

/-- Theorem 13: Nested volume lower bound `2*(N - k1) ≤ log2Det` for `k0 ≤ k1 ≤ N`. -/
theorem log2Det_ge_nested_lower (n k0 k1 : Nat) (h01 : k0 ≤ k1) (h1n : k1 ≤ n) :
    2 * (n - k1) ≤ log2DetConstrD n k0 k1 := by
  unfold log2DetConstrD
  apply Nat.le_sub_of_add_le
  have h1 : 2 * (n - k1) + (k0 + k1) ≤ 2 * (n - k1) + (k1 + k1) :=
    Nat.add_le_add_left (Nat.add_le_add_right h01 k1) _
  have h2 : k1 + k1 = 2 * k1 := by rw [Nat.two_mul]
  have h3 : 2 * (n - k1) + 2 * k1 = 2 * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h1n]
  rw [h2, h3] at h1
  exact h1

/-- Theorem 14: Exact index-volume product `2^(2N - (k0+k1)) * 2^(k0+k1) = 2^(2N)`. -/
theorem det_volume_index_identity (n k0 k1 : Nat) (hsum : k0 + k1 ≤ 2 * n) :
    2 ^ (log2DetConstrD n k0 k1) * 2 ^ (k0 + k1) = 2 ^ (2 * n) := by
  unfold log2DetConstrD
  rw [← Nat.pow_add, Nat.sub_add_cancel hsum]

/-! ### Part 4: Exact `RatQ` Arikan Channel Polarization & Bhattacharyya Bounds -/

def zPlus (z : RatQ) : RatQ := RatQ.mul z z

def zMinusBound (z : RatQ) : RatQ := RatQ.sub (RatQ.add z z) (RatQ.mul z z)

private theorem arikan_cons_reduced (I I_minus I_plus : RatQ)
    (hcons : RatQ.eqv (RatQ.add I_minus I_plus) (RatQ.add I I)) :
    I_minus.num * (I.den : Int) * (I_plus.den : Int) +
    I_plus.num * (I.den : Int) * (I_minus.den : Int) =
    I.num * (I_minus.den : Int) * (I_plus.den : Int) +
    I.num * (I_plus.den : Int) * (I_minus.den : Int) := by
  unfold RatQ.eqv RatQ.add at hcons
  simp only [Int.natCast_mul] at hcons
  have hdi : (0 : Int) < (I.den : Int) := RatQ.den_int_pos I
  have hdi_ne : (I.den : Int) ≠ 0 := Int.ne_of_gt hdi
  have h1 : (I_minus.num * (I_plus.den : Int) + I_plus.num * (I_minus.den : Int)) * (I.den : Int) =
      (I.num + I.num) * ((I_minus.den : Int) * (I_plus.den : Int)) := by
    apply Int.eq_of_mul_eq_mul_right hdi_ne
    rw [Int.mul_assoc, hcons, ← Int.add_mul I.num I.num (I.den : Int),
        Int.mul_right_comm (I.num + I.num) (I.den : Int)]
  rw [Int.add_mul, Int.mul_right_comm I_minus.num, Int.mul_right_comm I_plus.num] at h1
  rw [Int.add_mul I.num I.num] at h1
  rw [← Int.mul_assoc I.num (I_minus.den : Int) (I_plus.den : Int)] at h1
  have hswap : I.num * (I_minus.den : Int) * (I_plus.den : Int) =
      I.num * (I_plus.den : Int) * (I_minus.den : Int) :=
    Int.mul_right_comm I.num (I_minus.den : Int) (I_plus.den : Int)
  rw [h1, hswap]

/-- Theorem 15: Arikan polarization conservation `I^- + I^+ = 2I` and `I^- ≤ I` implies `I ≤ I^+`. -/
theorem arikan_capacity_upgrade (I I_minus I_plus : RatQ)
    (hcons : RatQ.eqv (RatQ.add I_minus I_plus) (RatQ.add I I))
    (hdeg : RatQ.le I_minus I) :
    RatQ.le I I_plus := by
  unfold RatQ.le at hdeg ⊢
  have hdm : (0 : Int) < (I_minus.den : Int) := RatQ.den_int_pos I_minus
  have hdp : (0 : Int) < (I_plus.den : Int) := RatQ.den_int_pos I_plus
  have heq := arikan_cons_reduced I I_minus I_plus hcons
  have hdeg' : I_minus.num * (I.den : Int) * (I_plus.den : Int) ≤
      I.num * (I_minus.den : Int) * (I_plus.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hdeg (Int.le_of_lt hdp)
  have hcomb : I.num * (I_plus.den : Int) * (I_minus.den : Int) ≤
      I_plus.num * (I.den : Int) * (I_minus.den : Int) := by
    have hstep := Int.add_le_add_right hdeg' (I_plus.num * (I.den : Int) * (I_minus.den : Int))
    rw [heq] at hstep
    exact Int.le_of_add_le_add_left hstep
  exact Int.le_of_mul_le_mul_right hcomb hdm

/-- Theorem 16: Strict Arikan polarization upgrade: `I^- < I` implies `I < I^+`. -/
theorem arikan_capacity_strict_upgrade (I I_minus I_plus : RatQ)
    (hcons : RatQ.eqv (RatQ.add I_minus I_plus) (RatQ.add I I))
    (hdeg : RatQ.lt I_minus I) :
    RatQ.lt I I_plus := by
  unfold RatQ.lt at hdeg ⊢
  have hdm : (0 : Int) < (I_minus.den : Int) := RatQ.den_int_pos I_minus
  have hdp : (0 : Int) < (I_plus.den : Int) := RatQ.den_int_pos I_plus
  have heq := arikan_cons_reduced I I_minus I_plus hcons
  have hdeg' : I_minus.num * (I.den : Int) * (I_plus.den : Int) <
      I.num * (I_minus.den : Int) * (I_plus.den : Int) :=
    Int.mul_lt_mul_of_pos_right hdeg hdp
  have hcomb : I.num * (I_plus.den : Int) * (I_minus.den : Int) <
      I_plus.num * (I.den : Int) * (I_minus.den : Int) := by
    have hstep := Int.add_lt_add_right hdeg' (I_plus.num * (I.den : Int) * (I_minus.den : Int))
    rw [heq] at hstep
    exact Int.lt_of_add_lt_add_left hstep
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hdm)

/-- Theorem 17: Bhattacharyya plus-branch strict decay `0 < Z < 1 → Z^2 < Z`. -/
theorem bhattacharyya_plus_strict_decay (z : RatQ)
    (hpos : RatQ.lt RatQ.zero z) (hlt1 : RatQ.lt z RatQ.one) :
    RatQ.lt (zPlus z) z := by
  have hzpos : 0 < z.num := RatQ.pos_num_of_zero_lt hpos
  have hzlt : z.num < (z.den : Int) := by
    unfold RatQ.lt RatQ.one RatQ.ofInt at hlt1
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [h1, Int.mul_one, Int.one_mul] at hlt1
    exact hlt1
  unfold zPlus RatQ.lt RatQ.mul
  rw [Int.natCast_mul]
  have hd : (0 : Int) < (z.den : Int) := RatQ.den_int_pos z
  have h1 : z.num * z.num < z.num * (z.den : Int) := Int.mul_lt_mul_of_pos_left hzlt hzpos
  have h2 : z.num * z.num * (z.den : Int) < z.num * (z.den : Int) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hd
  rw [Int.mul_assoc z.num (z.den : Int) (z.den : Int)] at h2
  exact h2

/-- Theorem 18: Bhattacharyya minus-branch strict upper bound `Z < 1 → 2Z - Z^2 < 1`. -/
theorem bhattacharyya_minus_lt_one (z : RatQ)
    (hlt1 : RatQ.lt z RatQ.one) :
    RatQ.lt (zMinusBound z) RatQ.one := by
  have hzlt : z.num < (z.den : Int) := by
    unfold RatQ.lt RatQ.one RatQ.ofInt at hlt1
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [h1, Int.mul_one, Int.one_mul] at hlt1
    exact hlt1
  unfold zMinusBound RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.mul RatQ.one RatQ.ofInt
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  simp only [h1c, Int.mul_one, Int.one_mul, Int.natCast_mul]
  have hd : (0 : Int) < (z.den : Int) := RatQ.den_int_pos z
  have hdiff : (0 : Int) < (z.den : Int) - z.num := Int.sub_pos.mpr hzlt
  have hsq : (0 : Int) < ((z.den : Int) - z.num) * ((z.den : Int) - z.num) := Int.mul_pos hdiff hdiff
  have hexp : ((z.den : Int) - z.num) * ((z.den : Int) - z.num) =
      (z.den : Int) * (z.den : Int) - ((z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num) := by
    rw [RatQ.int_sub_sq_expand]
    have h2 : 2 * (z.den : Int) * z.num = z.num * (z.den : Int) + z.num * (z.den : Int) := by
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_comm (z.den : Int) z.num]
    have hna : -((z.num * (z.den : Int) + z.num * (z.den : Int)) + -(z.num * z.num)) =
        -(z.num * (z.den : Int) + z.num * (z.den : Int)) + -(-(z.num * z.num)) := Int.neg_add
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, hna, Int.neg_neg]
    rw [Int.add_comm (-(z.num * (z.den : Int) + z.num * (z.den : Int))) (z.num * z.num)]
    rw [Int.add_assoc ((z.den : Int) * (z.den : Int)) (z.num * z.num)]
  rw [hexp] at hsq
  have hmain : (z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num <
      (z.den : Int) * (z.den : Int) := Int.sub_pos.mp hsq
  have hdd : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos hd hd
  have hscaled := Int.mul_lt_mul_of_pos_right hmain hdd
  have hl : (z.num * (z.den : Int) + z.num * (z.den : Int)) * ((z.den : Int) * (z.den : Int)) +
      -(z.num * z.num) * ((z.den : Int) * (z.den : Int)) =
      ((z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num) * ((z.den : Int) * (z.den : Int)) := by
    rw [Int.sub_mul, Int.neg_mul, ← Int.sub_eq_add_neg]
  rw [hl]
  exact hscaled

/-- Theorem 19: Bhattacharyya minus-branch strict increase `0 < Z < 1 → Z < 2Z - Z^2`. -/
theorem bhattacharyya_minus_gt_z (z : RatQ)
    (hpos : RatQ.lt RatQ.zero z) (hlt1 : RatQ.lt z RatQ.one) :
    RatQ.lt z (zMinusBound z) := by
  have hzpos : 0 < z.num := RatQ.pos_num_of_zero_lt hpos
  have hzlt : z.num < (z.den : Int) := by
    unfold RatQ.lt RatQ.one RatQ.ofInt at hlt1
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [h1, Int.mul_one, Int.one_mul] at hlt1
    exact hlt1
  unfold zMinusBound RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.mul
  simp only [Int.natCast_mul]
  have hd : (0 : Int) < (z.den : Int) := RatQ.den_int_pos z
  have hdd : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos hd hd
  have h1 : z.num * z.num < z.num * (z.den : Int) := Int.mul_lt_mul_of_pos_left hzlt hzpos
  have h2 : z.num * (z.den : Int) < (z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num := by
    have hdiff : 0 < z.num * (z.den : Int) - z.num * z.num := Int.sub_pos.mpr h1
    have hadd := Int.lt_add_of_pos_right (z.num * (z.den : Int)) hdiff
    have heq : z.num * (z.den : Int) + (z.num * (z.den : Int) - z.num * z.num) =
        (z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
    rw [heq] at hadd; exact hadd
  have h3 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos hd hdd)
  have hl : z.num * ((z.den : Int) * (z.den : Int) * ((z.den : Int) * (z.den : Int))) =
      z.num * (z.den : Int) * ((z.den : Int) * ((z.den : Int) * (z.den : Int))) := by
    rw [Int.mul_assoc z.num, Int.mul_assoc (z.den : Int)]
  have hr : ((z.num * (z.den : Int) + z.num * (z.den : Int)) * ((z.den : Int) * (z.den : Int)) +
      -(z.num * z.num) * ((z.den : Int) * (z.den : Int))) * (z.den : Int) =
      ((z.num * (z.den : Int) + z.num * (z.den : Int)) - z.num * z.num) *
        ((z.den : Int) * ((z.den : Int) * (z.den : Int))) := by
    rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul, Int.mul_assoc,
        Int.mul_comm ((z.den : Int) * (z.den : Int)) (z.den : Int)]
  rw [hl, hr]
  exact h3

/-- Theorem 20: Exact Bhattacharyya upper-envelope conservation `Z^+ + (2Z - Z^2) = 2Z`. -/
theorem bhattacharyya_sum_conservation (z : RatQ) :
    RatQ.eqv (RatQ.add (zPlus z) (zMinusBound z)) (RatQ.add z z) := by
  unfold zPlus zMinusBound RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul
  simp only [Int.natCast_mul]
  let n := z.num
  let d : Int := (z.den : Int)
  change (n * n * (d * d * (d * d)) + ((n * d + n * d) * (d * d) + -(n * n) * (d * d)) * (d * d)) * (d * d) =
         (n * d + n * d) * (d * d * (d * d * (d * d)))
  have h1 : n * n * (d * d * (d * d)) + ((n * d + n * d) * (d * d) + -(n * n) * (d * d)) * (d * d) =
      (n * d + n * d) * (d * d * (d * d)) := by
    rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (n * d + n * d), Int.mul_assoc (n * n)]
    rw [Int.add_left_comm (n * n * (d * d * (d * d))) ((n * d + n * d) * (d * d * (d * d))),
        Int.add_right_neg, Int.add_zero]
  rw [h1, Int.mul_assoc (n * d + n * d), Int.mul_assoc (d * d) (d * d) (d * d)]

end PolarNestQuant.PolarConstrD
