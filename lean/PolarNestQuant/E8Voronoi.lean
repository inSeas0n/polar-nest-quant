/-
  PolarNestQuant.E8Voronoi — NestQuant Appendix E 2E_8 Basis, Conway-Sloane
  Two-Coset Parity-Flip Nearest-Point Decoder & Definition 4.1 Voronoi Modulo Codes.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx, 0 native_decide).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/
import Vendor.ConstellationCoreSingle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarNestQuant.E8Voronoi

open ConstellationCore

/-- 8-dimensional integer vector representation (zero-overhead unrolled structure). -/
structure Vec8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  deriving Repr, DecidableEq

namespace Vec8

def zero : Vec8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def ones : Vec8 := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩

def add (u v : Vec8) : Vec8 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3,
   u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7⟩

def sub (u v : Vec8) : Vec8 :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3,
   u.x4 - v.x4, u.x5 - v.x5, u.x6 - v.x6, u.x7 - v.x7⟩

def neg (u : Vec8) : Vec8 :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩

def scale (c : Int) (u : Vec8) : Vec8 :=
  ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3,
   c * u.x4, c * u.x5, c * u.x6, c * u.x7⟩

def sum (u : Vec8) : Int :=
  u.x0 + u.x1 + u.x2 + u.x3 + u.x4 + u.x5 + u.x6 + u.x7

def dot (u v : Vec8) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

def normSq (u : Vec8) : Int := dot u u

def distSq (u v : Vec8) : Int := normSq (sub u v)

def distSqScaled (s : Int) (y c : Vec8) : Int :=
  normSq (sub y (scale s c))

def toList (u : Vec8) : List Int :=
  [u.x0, u.x1, u.x2, u.x3, u.x4, u.x5, u.x6, u.x7]

end Vec8

/-! ### Constructive Zero-Choice `Int` Linear Reflection & Modular Helpers -/

private theorem add8_add8 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) + (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) =
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) + (a7 + b7) := by
  have h2 : ∀ (x y z w : Int), (x + y) + (z + w) = (x + z) + (y + w) := by
    intro x y z w
    rw [Int.add_assoc x y (z + w), Int.add_left_comm y z w, ← Int.add_assoc x z (y + w)]
  rw [h2 _ a7 _ b7, h2 _ a6 _ b6, h2 _ a5 _ b5, h2 _ a4 _ b4,
      h2 _ a3 _ b3, h2 _ a2 _ b2, h2 a0 a1 b0 b1]

private theorem sub8_sub8 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) =
    (a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4) + (a5 - b5) + (a6 - b6) + (a7 - b7) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  exact add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 (-b0) (-b1) (-b2) (-b3) (-b4) (-b5) (-b6) (-b7)

private theorem dot_add_left (c d v : Vec8) :
    Vec8.dot c v + Vec8.dot d v = Vec8.dot (Vec8.add c d) v := by
  cases c; cases d; cases v
  simp only [Vec8.dot, Vec8.add]
  rw [add8_add8]
  simp only [Int.add_mul]

private theorem dot_sub_left (c d v : Vec8) :
    Vec8.dot c v - Vec8.dot d v = Vec8.dot (Vec8.sub c d) v := by
  cases c; cases d; cases v
  simp only [Vec8.dot, Vec8.sub]
  rw [sub8_sub8]
  simp only [Int.sub_mul]

private theorem dot_scale_left (k : Int) (c v : Vec8) :
    k * Vec8.dot c v = Vec8.dot (Vec8.scale k c) v := by
  cases c; cases v
  simp only [Vec8.dot, Vec8.scale, Int.mul_add, Int.mul_assoc]

private theorem int_emod2_cases (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by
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

private theorem int_eq_mul_ediv_of_emod_zero {x m : Int} (h : x % m = 0) :
    x = m * (x / m) := by
  have hd := Int.mul_ediv_add_emod x m
  rw [h, Int.add_zero] at hd
  exact hd.symm

private theorem int_eq_two_mul_add_one {x : Int} (h : x % 2 = 1) :
    x = 2 * (x / 2) + 1 := by
  have hd := Int.mul_ediv_add_emod x 2
  rw [h] at hd
  exact hd.symm

private theorem int_sub_emod2_zero {a b : Int} (h : a % 2 = b % 2) : (a - b) % 2 = 0 := by
  have ha := Int.mul_ediv_add_emod a 2
  have hb := Int.mul_ediv_add_emod b 2
  have hsub : a - b = 2 * (a / 2 - b / 2) := by
    rw [Int.mul_sub]
    have h1 : a - b = (2 * (a / 2) + a % 2) - (2 * (b / 2) + b % 2) := by rw [ha, hb]
    rw [h1, h, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc (2 * (a / 2))]
    rw [Int.add_left_comm (b % 2) (-(2 * (b / 2))) (-(b % 2)), Int.add_right_neg, Int.add_zero]
    rw [← Int.sub_eq_add_neg]
  rw [hsub, Int.mul_emod_right]

private theorem int_exists_mul_of_emod_zero {x m : Int} (h : x % m = 0) :
    ∃ q : Int, x = m * q :=
  ⟨x / m, int_eq_mul_ediv_of_emod_zero h⟩

private theorem int_sub_div2_mul2 {a b : Int} (h : a % 2 = b % 2) :
    2 * ((2 * a - 2 * b) / 4) = a - b := by
  rcases int_exists_mul_of_emod_zero (int_sub_emod2_zero h) with ⟨q, hq⟩
  have h4 : 2 * a - 2 * b = 4 * q := by
    rw [← Int.mul_sub, hq, ← Int.mul_assoc]; rfl
  rw [h4, Int.mul_ediv_cancel_left _ (by decide : (4 : Int) ≠ 0), hq]

private theorem int_emod2_add_eq {a b c d : Int} (h1 : a % 2 = b % 2) (h2 : c % 2 = d % 2) :
    (a + c) % 2 = (b + d) % 2 := by
  rw [Int.add_emod a c 2, Int.add_emod b d 2, h1, h2]

private theorem int_emod2_neg_eq {a b : Int} (h : a % 2 = b % 2) : (-a) % 2 = (-b) % 2 := by
  rcases int_exists_mul_of_emod_zero (int_sub_emod2_zero h) with ⟨q, hq⟩
  have hba : -b = -a + 2 * q := by
    have h1 : -a + (a - b) = -b := by
      rw [Int.sub_eq_add_neg, ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    rw [← h1, hq]
  rw [hba, Int.add_mul_emod_self_left]

private theorem int_emod2_mul_eq (k : Int) {a b : Int} (h : a % 2 = b % 2) :
    (k * a) % 2 = (k * b) % 2 := by
  rw [Int.mul_emod k a 2, Int.mul_emod k b 2, h]

private theorem int_emod4_add_zero {a b : Int} (ha : a % 4 = 0) (hb : b % 4 = 0) :
    (a + b) % 4 = 0 := by
  rw [Int.add_emod, ha, hb]; decide

private theorem int_emod4_neg_zero {a : Int} (ha : a % 4 = 0) : (-a) % 4 = 0 := by
  have hd := int_eq_mul_ediv_of_emod_zero ha
  have hn : -a = 4 * -(a / 4) := by rw [Int.mul_neg, ← hd]
  rw [hn, Int.mul_emod_right]

private theorem int_add8_le {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) :
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 ≤ b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 :=
  RatQ.int_add_le_add
    (RatQ.int_add_le_add
      (RatQ.int_add_le_add
        (RatQ.int_add_le_add
          (RatQ.int_add_le_add
            (RatQ.int_add_le_add
              (RatQ.int_add_le_add h0 h1) h2) h3) h4) h5) h6) h7

private theorem int_natAbs_le_of_bounds {x m : Int} (hlo : -m ≤ x) (hhi : x ≤ m) :
    (x.natAbs : Int) ≤ m := by
  cases x with
  | ofNat n => exact hhi
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : Nat) : Int) := rfl
    have hle : -(Int.negSucc n) ≤ m := by
      have h1 := Int.neg_le_neg hlo
      rw [Int.neg_neg] at h1
      exact h1
    rw [hneg] at hle
    exact hle

private theorem int_le_natAbs (x : Int) : x ≤ (x.natAbs : Int) := by
  cases x with
  | ofNat n => exact Int.le_refl _
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg (n + 1))

private theorem int_neg_le_natAbs (x : Int) : -x ≤ (x.natAbs : Int) := by
  cases x with
  | ofNat n =>
    have h0 : -((n : Int)) ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)
    exact Int.le_trans h0 (Int.natCast_nonneg n)
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : Nat) : Int) := rfl
    rw [hneg]; exact Int.le_refl _

private theorem int_natAbs_eq_of_nonneg {x : Int} (h : 0 ≤ x) : (x.natAbs : Int) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) h)

private theorem int_natAbs_eq_neg_of_le_zero {x : Int} (h : x ≤ 0) : (x.natAbs : Int) = -x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      exact False.elim (Int.not_le.mpr (Int.ofNat_lt.mpr (Nat.succ_pos m)) h)
  | negSucc n => rfl

/-! ### NestQuant Appendix E Integer `2E_8` Basis Matrix `G` & Scaled Inverse `4 * G^{-1}` -/

abbrev Mat8 := Fin 8 → Fin 8 → Int

def matG : Mat8
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨6, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 1 | ⟨4, _⟩, ⟨1, _⟩ => 4
  | ⟨4, _⟩, ⟨2, _⟩ => 2 | ⟨4, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 2 | ⟨4, _⟩, ⟨5, _⟩ => 2
  | ⟨4, _⟩, ⟨6, _⟩ => 2 | ⟨4, _⟩, ⟨7, _⟩ => 2
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨3, _⟩ => 2
  | ⟨6, _⟩, ⟨0, _⟩ => 1 | ⟨6, _⟩, ⟨5, _⟩ => 2
  | ⟨7, _⟩, ⟨0, _⟩ => 1 | ⟨7, _⟩, ⟨7, _⟩ => 2
  | _, _ => 0

def matGInv4 : Mat8
  | ⟨0, _⟩, ⟨0, _⟩ => 4
  | ⟨1, _⟩, ⟨0, _⟩ => 5  | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => -1 | ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨4, _⟩ => 1  | ⟨1, _⟩, ⟨5, _⟩ => -1 | ⟨1, _⟩, ⟨6, _⟩ => -1 | ⟨1, _⟩, ⟨7, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => -2 | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => -2 | ⟨3, _⟩, ⟨5, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => -2 | ⟨4, _⟩, ⟨2, _⟩ => 2
  | ⟨5, _⟩, ⟨0, _⟩ => -2 | ⟨5, _⟩, ⟨6, _⟩ => 2
  | ⟨6, _⟩, ⟨0, _⟩ => -2 | ⟨6, _⟩, ⟨3, _⟩ => 2
  | ⟨7, _⟩, ⟨0, _⟩ => -2 | ⟨7, _⟩, ⟨7, _⟩ => 2
  | _, _ => 0

def matMul8 (A B : Mat8) : Mat8 :=
  fun i j =>
    A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
    A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
    A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
    A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j +
    A i ⟨4, by decide⟩ * B ⟨4, by decide⟩ j +
    A i ⟨5, by decide⟩ * B ⟨5, by decide⟩ j +
    A i ⟨6, by decide⟩ * B ⟨6, by decide⟩ j +
    A i ⟨7, by decide⟩ * B ⟨7, by decide⟩ j

def matTranspose8 (A : Mat8) : Mat8 := fun i j => A j i

def matGramG : Mat8 := matMul8 (matTranspose8 matG) matG

def matScaleId8 (c : Int) : Mat8 := fun i j => if i = j then c else 0

/-- Exact row-permutation `P` (`[0, 4, 1, 5, 2, 6, 3, 7]`, 6 inversions = even, `det P = +1`). -/
def permIdx : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨3, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

def matPermP : Mat8 := fun i j => if permIdx i = j then 1 else 0

/-- Unit lower-triangular factor `L` (`diag = 1`, `col 0 = 1`). -/
def matL : Mat8 := fun i j =>
  if i = j then 1 else if j.val = 0 then 1 else 0

/-- Upper-triangular factor `U` with diagonal `[1, 4, 2, 2, 2, 2, 2, 2]`. -/
def matU : Mat8
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 4
  | ⟨1, _⟩, ⟨2, _⟩ => 2 | ⟨1, _⟩, ⟨3, _⟩ => 2 | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨1, _⟩, ⟨5, _⟩ => 2 | ⟨1, _⟩, ⟨6, _⟩ => 2 | ⟨1, _⟩, ⟨7, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 2
  | ⟨5, _⟩, ⟨5, _⟩ => 2
  | ⟨6, _⟩, ⟨6, _⟩ => 2
  | ⟨7, _⟩, ⟨7, _⟩ => 2
  | _, _ => 0

def diagProd8 (A : Mat8) : Int :=
  A ⟨0, by decide⟩ ⟨0, by decide⟩ *
  A ⟨1, by decide⟩ ⟨1, by decide⟩ *
  A ⟨2, by decide⟩ ⟨2, by decide⟩ *
  A ⟨3, by decide⟩ ⟨3, by decide⟩ *
  A ⟨4, by decide⟩ ⟨4, by decide⟩ *
  A ⟨5, by decide⟩ ⟨5, by decide⟩ *
  A ⟨6, by decide⟩ ⟨6, by decide⟩ *
  A ⟨7, by decide⟩ ⟨7, by decide⟩

def inversionCountPerm : Nat :=
  let ps : List Nat := [0, 4, 1, 5, 2, 6, 3, 7]
  let rec go : List Nat → Nat
    | [] => 0
    | h :: t => (t.filter (fun x => h > x)).length + go t
  go ps

def permSign : Int := if inversionCountPerm % 2 = 0 then 1 else -1

/-- Matrix-vector products `G * v` and `(4 * G^{-1}) * x`. -/
def mulG (v : Vec8) : Vec8 :=
  ⟨v.x0,
   v.x0 + 2 * v.x2,
   v.x0 + 2 * v.x4,
   v.x0 + 2 * v.x6,
   v.x0 + 4 * v.x1 + 2 * v.x2 + 2 * v.x3 + 2 * v.x4 + 2 * v.x5 + 2 * v.x6 + 2 * v.x7,
   v.x0 + 2 * v.x3,
   v.x0 + 2 * v.x5,
   v.x0 + 2 * v.x7⟩

def mulGInv4 (x : Vec8) : Vec8 :=
  ⟨4 * x.x0,
   5 * x.x0 - x.x1 - x.x2 - x.x3 + x.x4 - x.x5 - x.x6 - x.x7,
   2 * x.x1 - 2 * x.x0,
   2 * x.x5 - 2 * x.x0,
   2 * x.x2 - 2 * x.x0,
   2 * x.x6 - 2 * x.x0,
   2 * x.x3 - 2 * x.x0,
   2 * x.x7 - 2 * x.x0⟩

def div4Vec (x : Vec8) : Vec8 :=
  ⟨x.x0 / 4, x.x1 / 4, x.x2 / 4, x.x3 / 4,
   x.x4 / 4, x.x5 / 4, x.x6 / 4, x.x7 / 4⟩

def invG (x : Vec8) : Vec8 := div4Vec (mulGInv4 x)

/-! ### `2E_8` & `2D_8` Lattice Membership Predicates -/

def sameParity8 (x : Vec8) : Prop :=
  x.x1 % 2 = x.x0 % 2 ∧
  x.x2 % 2 = x.x0 % 2 ∧
  x.x3 % 2 = x.x0 % 2 ∧
  x.x4 % 2 = x.x0 % 2 ∧
  x.x5 % 2 = x.x0 % 2 ∧
  x.x6 % 2 = x.x0 % 2 ∧
  x.x7 % 2 = x.x0 % 2

def is2E8 (x : Vec8) : Prop :=
  sameParity8 x ∧ Vec8.sum x % 4 = 0

def is2D8 (x : Vec8) : Prop :=
  x.x0 % 2 = 0 ∧ sameParity8 x ∧ Vec8.sum x % 4 = 0

def is2E8Bool (x : Vec8) : Bool :=
  let p := x.x0 % 2
  (x.x1 % 2 == p) && (x.x2 % 2 == p) && (x.x3 % 2 == p) &&
  (x.x4 % 2 == p) && (x.x5 % 2 == p) && (x.x6 % 2 == p) &&
  (x.x7 % 2 == p) && (Vec8.sum x % 4 == 0)

/-! ### Matrix Algebraic Theorems (`det(G) = +256`, `4 * G^{-1}`, Even Gram) -/

/-- Theorem 1: Right exact integer inverse `G * (4 * G^{-1}) = 4 * I_8`. -/
theorem matG_mul_ginv4_right : ∀ (i j : Fin 8), matMul8 matG matGInv4 i j = matScaleId8 4 i j := by
  decide

/-- Theorem 2: Left exact integer inverse `(4 * G^{-1}) * G = 4 * I_8`. -/
theorem ginv4_mul_matG_left : ∀ (i j : Fin 8), matMul8 matGInv4 matG i j = matScaleId8 4 i j := by
  decide

/-- Theorem 3: Exact even Gram diagonal `[8, 16, 8, 8, 8, 8, 8, 8]`. -/
theorem gramG_diag :
    [matGramG ⟨0, by decide⟩ ⟨0, by decide⟩, matGramG ⟨1, by decide⟩ ⟨1, by decide⟩,
     matGramG ⟨2, by decide⟩ ⟨2, by decide⟩, matGramG ⟨3, by decide⟩ ⟨3, by decide⟩,
     matGramG ⟨4, by decide⟩ ⟨4, by decide⟩, matGramG ⟨5, by decide⟩ ⟨5, by decide⟩,
     matGramG ⟨6, by decide⟩ ⟨6, by decide⟩, matGramG ⟨7, by decide⟩ ⟨7, by decide⟩] =
    [8, 16, 8, 8, 8, 8, 8, 8] := by
  decide

/-- Theorem 4: Every entry of `G^T G` is divisible by 4. -/
theorem gramG_entries_mod4 : ∀ (i j : Fin 8), matGramG i j % 4 = 0 := by
  decide

/-- Theorem 5: Every diagonal entry of `G^T G` is divisible by 8. -/
theorem gramG_diag_mod8 : ∀ (i : Fin 8), matGramG i i % 8 = 0 := by
  decide

/-- Theorem 6: Exact PLU factorization `P * G = L * U` with unit lower `L`, upper `U`, even `P`. -/
theorem matG_PLU_factorization :
    (∀ (i j : Fin 8), matMul8 matPermP matG i j = matMul8 matL matU i j) ∧
    (∀ (i j : Fin 8), i.val < j.val → matL i j = 0) ∧
    (∀ (i : Fin 8), matL i i = 1) ∧
    (∀ (i j : Fin 8), j.val < i.val → matU i j = 0) := by
  decide

/-- Theorem 7: Exact determinant `det(G) = permSign * diagProd(L) * diagProd(U) = +256`. -/
theorem matG_det_eq_256 :
    permSign = 1 ∧ diagProd8 matL = 1 ∧ diagProd8 matU = 256 ∧
    permSign * diagProd8 matL * diagProd8 matU = 256 := by
  decide

private def rowG0 : Vec8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
private def rowG1 : Vec8 := ⟨1, 0, 2, 0, 0, 0, 0, 0⟩
private def rowG2 : Vec8 := ⟨1, 0, 0, 0, 2, 0, 0, 0⟩
private def rowG3 : Vec8 := ⟨1, 0, 0, 0, 0, 0, 2, 0⟩
private def rowG4 : Vec8 := ⟨1, 4, 2, 2, 2, 2, 2, 2⟩
private def rowG5 : Vec8 := ⟨1, 0, 0, 2, 0, 0, 0, 0⟩
private def rowG6 : Vec8 := ⟨1, 0, 0, 0, 0, 2, 0, 0⟩
private def rowG7 : Vec8 := ⟨1, 0, 0, 0, 0, 0, 0, 2⟩

private theorem mulG_as_dots (v : Vec8) :
    (mulG v).x0 = Vec8.dot rowG0 v ∧ (mulG v).x1 = Vec8.dot rowG1 v ∧
    (mulG v).x2 = Vec8.dot rowG2 v ∧ (mulG v).x3 = Vec8.dot rowG3 v ∧
    (mulG v).x4 = Vec8.dot rowG4 v ∧ (mulG v).x5 = Vec8.dot rowG5 v ∧
    (mulG v).x6 = Vec8.dot rowG6 v ∧ (mulG v).x7 = Vec8.dot rowG7 v := by
  cases v with
  | mk v0 v1 v2 v3 v4 v5 v6 v7 =>
    simp only [mulG, Vec8.dot, rowG0, rowG1, rowG2, rowG3, rowG4, rowG5, rowG6, rowG7,
               Int.zero_mul, Int.one_mul, Int.add_zero]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Theorem 8: Vector-level exact inverse identity `(4 * G^{-1}) (G v) = 4 v`. -/
theorem mulGInv4_mulG (v : Vec8) : mulGInv4 (mulG v) = Vec8.scale 4 v := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := mulG_as_dots v
  have hmul2 : ∀ a b : Int, 2 * (a + 2 * b) - 2 * a = 4 * b := by
    intro a b
    rw [Int.mul_add, ← Int.mul_assoc 2 2 b]
    have h4c : (2 : Int) * 2 = 4 := rfl
    rw [h4c, Int.add_comm (2 * a) (4 * b), Int.add_sub_cancel]
  have hrow1 :
      5 * (mulG v).x0 - (mulG v).x1 - (mulG v).x2 - (mulG v).x3 +
      (mulG v).x4 - (mulG v).x5 - (mulG v).x6 - (mulG v).x7 = 4 * v.x1 := by
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [dot_scale_left, dot_sub_left, dot_sub_left, dot_sub_left,
        dot_add_left, dot_sub_left, dot_sub_left, dot_sub_left]
    have hcoeff :
        Vec8.sub (Vec8.sub (Vec8.sub (Vec8.add
          (Vec8.sub (Vec8.sub (Vec8.sub (Vec8.scale 5 rowG0) rowG1) rowG2) rowG3)
          rowG4) rowG5) rowG6) rowG7 = ⟨0, 4, 0, 0, 0, 0, 0, 0⟩ := by decide
    rw [hcoeff]
    simp [Vec8.dot]
  cases v with
  | mk v0 v1 v2 v3 v4 v5 v6 v7 =>
    simp only [mulGInv4, Vec8.scale, Vec8.mk.injEq]
    refine ⟨rfl, hrow1, hmul2 v0 v2, hmul2 v0 v3, hmul2 v0 v4, hmul2 v0 v5, hmul2 v0 v6, hmul2 v0 v7⟩

/-- Theorem 9: Every `G v` has uniform coordinate parity. -/
theorem mulG_same_parity (v : Vec8) : sameParity8 (mulG v) := by
  cases v with
  | mk v0 v1 v2 v3 v4 v5 v6 v7 =>
    simp only [sameParity8, mulG]
    have h4 : (v0 + 4 * v1 + 2 * v2 + 2 * v3 + 2 * v4 + 2 * v5 + 2 * v6 + 2 * v7) % 2 = v0 % 2 := by
      have h42 : 4 * v1 = 2 * (2 * v1) := by rw [← Int.mul_assoc]; rfl
      rw [h42, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.add_mul_emod_self_left]
    exact ⟨Int.add_mul_emod_self_left _ 2 _, Int.add_mul_emod_self_left _ 2 _,
           Int.add_mul_emod_self_left _ 2 _, h4, Int.add_mul_emod_self_left _ 2 _,
           Int.add_mul_emod_self_left _ 2 _, Int.add_mul_emod_self_left _ 2 _⟩

/-- Theorem 10: Every `G v` satisfies coordinate sum `≡ 0 (mod 4)`. -/
theorem mulG_sum_mod4 (v : Vec8) : Vec8.sum (mulG v) % 4 = 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := mulG_as_dots v
  unfold Vec8.sum
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [dot_add_left, dot_add_left, dot_add_left, dot_add_left,
      dot_add_left, dot_add_left, dot_add_left]
  have hsumc :
      Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add rowG0 rowG1) rowG2) rowG3) rowG4) rowG5) rowG6) rowG7 =
      Vec8.scale 4 ⟨2, 1, 1, 1, 1, 1, 1, 1⟩ := by decide
  rw [hsumc, ← dot_scale_left, Int.mul_emod_right]

/-- Theorem 11: Every `G v` belongs to `2E_8`. -/
theorem mulG_is2E8 (v : Vec8) : is2E8 (mulG v) :=
  ⟨mulG_same_parity v, mulG_sum_mod4 v⟩

private theorem sq_mod2_eq (a : Int) : (a * a) % 2 = a % 2 := by
  rw [Int.mul_emod]
  rcases int_emod2_cases a with h | h <;> rw [h] <;> decide

private theorem odd_sq_mod8 (a : Int) : ((2 * a + 1) * (2 * a + 1)) % 8 = 1 := by
  have hfact : (2 * a + 1) * (2 * a + 1) = 4 * (a * (a + 1)) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h1' : 2 * a * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc 2, Int.mul_left_comm a 2 a, ← Int.mul_assoc 2]; rfl
    have h2' : 4 * (a * (a + 1)) = 4 * (a * a) + 4 * a := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
    have h4a : 2 * a + 2 * a = 4 * a := by rw [← Int.add_mul]; rfl
    have h11 : (1 : Int) * 1 = 1 := rfl
    rw [h1', h2', h11, Int.add_assoc (4 * (a * a)) (2 * a), Int.add_assoc (4 * (a * a)) (4 * a),
        ← Int.add_assoc (2 * a) (2 * a) 1, h4a]
  have heven : (a * (a + 1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.add_emod]
    rcases int_emod2_cases a with h | h <;> rw [h] <;> decide
  rcases int_exists_mul_of_emod_zero heven with ⟨q, hq⟩
  have h8 : 4 * (a * (a + 1)) = 8 * q := by rw [hq, ← Int.mul_assoc]; rfl
  rw [hfact, h8, Int.add_comm, Int.add_mul_emod_self_left]
  decide

private theorem mul4_emod8_of_sum_even (s : Int) (hs : s % 2 = 0) : (4 * s) % 8 = 0 := by
  rcases int_exists_mul_of_emod_zero hs with ⟨q, hq⟩
  have h8 : 4 * s = 8 * q := by rw [hq, ← Int.mul_assoc]; rfl
  rw [h8, Int.mul_emod_right]

/-- Theorem 12: Even-lattice norm divisibility `||x||^2 ≡ 0 (mod 8)` for every `x ∈ 2E_8`. -/
theorem is2E8_normSq_mod8 (x : Vec8) (hx : is2E8 x) : Vec8.normSq x % 8 = 0 := by
  cases x with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    rcases hx with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hsum⟩
    dsimp only [] at h1 h2 h3 h4 h5 h6 h7
    simp only [Vec8.sum] at hsum
    simp only [Vec8.normSq, Vec8.dot]
    rcases int_emod2_cases x0 with hr0 | hr1
    · have e0 := int_eq_mul_ediv_of_emod_zero hr0
      have e1 := int_eq_mul_ediv_of_emod_zero (h1.trans hr0)
      have e2 := int_eq_mul_ediv_of_emod_zero (h2.trans hr0)
      have e3 := int_eq_mul_ediv_of_emod_zero (h3.trans hr0)
      have e4 := int_eq_mul_ediv_of_emod_zero (h4.trans hr0)
      have e5 := int_eq_mul_ediv_of_emod_zero (h5.trans hr0)
      have e6 := int_eq_mul_ediv_of_emod_zero (h6.trans hr0)
      have e7 := int_eq_mul_ediv_of_emod_zero (h7.trans hr0)
      let q0 := x0 / 2; let q1 := x1 / 2; let q2 := x2 / 2; let q3 := x3 / 2
      let q4 := x4 / 2; let q5 := x5 / 2; let q6 := x6 / 2; let q7 := x7 / 2
      have hsum2 : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 =
          2 * (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) := by
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Int.mul_add]; rfl
      have hqs : (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) % 2 = 0 := by
        rw [hsum2] at hsum
        rcases int_exists_mul_of_emod_zero hsum with ⟨t, ht⟩
        have h24 : 2 * (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) = 2 * (2 * t) := by
          rw [← Int.mul_assoc]; exact ht
        have hqeq := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h24
        rw [hqeq, Int.mul_emod_right]
      have hsq_sum_even :
          (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4 + q5 * q5 + q6 * q6 + q7 * q7) % 2 = 0 := by
        have hmod :
            (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4 + q5 * q5 + q6 * q6 + q7 * q7) % 2 =
            (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) % 2 := by
          exact int_emod2_add_eq
            (int_emod2_add_eq
              (int_emod2_add_eq
                (int_emod2_add_eq
                  (int_emod2_add_eq
                    (int_emod2_add_eq
                      (int_emod2_add_eq (sq_mod2_eq q0) (sq_mod2_eq q1))
                      (sq_mod2_eq q2)) (sq_mod2_eq q3)) (sq_mod2_eq q4)) (sq_mod2_eq q5))
              (sq_mod2_eq q6)) (sq_mod2_eq q7)
        rw [hmod, hqs]
      have h4sq : ∀ a : Int, (2 * a) * (2 * a) = 4 * (a * a) := by
        intro a; rw [Int.mul_assoc 2, Int.mul_left_comm a 2 a, ← Int.mul_assoc 2]; rfl
      rw [e0, e1, e2, e3, e4, e5, e6, e7]
      rw [h4sq q0, h4sq q1, h4sq q2, h4sq q3, h4sq q4, h4sq q5, h4sq q6, h4sq q7]
      have hfac : 4 * (q0 * q0) + 4 * (q1 * q1) + 4 * (q2 * q2) + 4 * (q3 * q3) +
          4 * (q4 * q4) + 4 * (q5 * q5) + 4 * (q6 * q6) + 4 * (q7 * q7) =
          4 * (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4 + q5 * q5 + q6 * q6 + q7 * q7) := by
        simp only [Int.mul_add]
      rw [hfac]
      exact mul4_emod8_of_sum_even _ hsq_sum_even
    · have e0 := int_eq_two_mul_add_one hr1
      have e1 := int_eq_two_mul_add_one (h1.trans hr1)
      have e2 := int_eq_two_mul_add_one (h2.trans hr1)
      have e3 := int_eq_two_mul_add_one (h3.trans hr1)
      have e4 := int_eq_two_mul_add_one (h4.trans hr1)
      have e5 := int_eq_two_mul_add_one (h5.trans hr1)
      have e6 := int_eq_two_mul_add_one (h6.trans hr1)
      have e7 := int_eq_two_mul_add_one (h7.trans hr1)
      rw [e0, e1, e2, e3, e4, e5, e6, e7]
      have hadd8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Int,
          a0 % 8 = 1 → a1 % 8 = 1 → a2 % 8 = 1 → a3 % 8 = 1 →
          a4 % 8 = 1 → a5 % 8 = 1 → a6 % 8 = 1 → a7 % 8 = 1 →
          (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) % 8 = 0 := by
        intro a0 a1 a2 a3 a4 a5 a6 a7 m0 m1 m2 m3 m4 m5 m6 m7
        rw [Int.add_emod _ a7 8, Int.add_emod _ a6 8, Int.add_emod _ a5 8,
            Int.add_emod _ a4 8, Int.add_emod _ a3 8, Int.add_emod _ a2 8,
            Int.add_emod a0 a1 8, m0, m1, m2, m3, m4, m5, m6, m7]
        decide
      exact hadd8 _ _ _ _ _ _ _ _
        (odd_sq_mod8 _) (odd_sq_mod8 _) (odd_sq_mod8 _) (odd_sq_mod8 _)
        (odd_sq_mod8 _) (odd_sq_mod8 _) (odd_sq_mod8 _) (odd_sq_mod8 _)

/-- Theorem 13: Additive lattice closure of `2E_8`. -/
theorem is2E8_add (x y : Vec8) (hx : is2E8 x) (hy : is2E8 y) : is2E8 (Vec8.add x y) := by
  cases x with | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
  cases y with | mk y0 y1 y2 y3 y4 y5 y6 y7 =>
  rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
  rcases hy with ⟨⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩, hys⟩
  dsimp only [] at hx1 hx2 hx3 hx4 hx5 hx6 hx7 hy1 hy2 hy3 hy4 hy5 hy6 hy7
  simp only [Vec8.sum] at hxs hys
  simp only [is2E8, sameParity8, Vec8.add, Vec8.sum]
  refine ⟨⟨int_emod2_add_eq hx1 hy1, int_emod2_add_eq hx2 hy2, int_emod2_add_eq hx3 hy3,
           int_emod2_add_eq hx4 hy4, int_emod2_add_eq hx5 hy5, int_emod2_add_eq hx6 hy6,
           int_emod2_add_eq hx7 hy7⟩, ?_⟩
  rw [← add8_add8]
  exact int_emod4_add_zero hxs hys

/-- Theorem 14: Negation closure of `2E_8`. -/
theorem is2E8_neg (x : Vec8) (hx : is2E8 x) : is2E8 (Vec8.neg x) := by
  cases x with | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
  rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
  dsimp only [] at hx1 hx2 hx3 hx4 hx5 hx6 hx7
  simp only [Vec8.sum] at hxs
  simp only [is2E8, sameParity8, Vec8.neg, Vec8.sum]
  refine ⟨⟨int_emod2_neg_eq hx1, int_emod2_neg_eq hx2, int_emod2_neg_eq hx3,
           int_emod2_neg_eq hx4, int_emod2_neg_eq hx5, int_emod2_neg_eq hx6,
           int_emod2_neg_eq hx7⟩, ?_⟩
  have hneg : -x0 + -x1 + -x2 + -x3 + -x4 + -x5 + -x6 + -x7 =
      -(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) := by
    simp only [Int.neg_add]
  rw [hneg]
  exact int_emod4_neg_zero hxs

/-- Theorem 15: Integer scalar-multiplication closure of `2E_8`. -/
theorem is2E8_scale (k : Int) (x : Vec8) (hx : is2E8 x) : is2E8 (Vec8.scale k x) := by
  cases x with | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
  rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
  dsimp only [] at hx1 hx2 hx3 hx4 hx5 hx6 hx7
  simp only [Vec8.sum] at hxs
  simp only [is2E8, sameParity8, Vec8.scale, Vec8.sum]
  refine ⟨⟨int_emod2_mul_eq k hx1, int_emod2_mul_eq k hx2, int_emod2_mul_eq k hx3,
           int_emod2_mul_eq k hx4, int_emod2_mul_eq k hx5, int_emod2_mul_eq k hx6,
           int_emod2_mul_eq k hx7⟩, ?_⟩
  have hsum_k : k * x0 + k * x1 + k * x2 + k * x3 + k * x4 + k * x5 + k * x6 + k * x7 =
      k * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) := by simp only [Int.mul_add]
  rw [hsum_k, Int.mul_emod, hxs, Int.mul_zero]; decide

/-- Theorem 16: Exact characterization bijection `is2E8 x ↔ mulG (invG x) = x`. -/
theorem is2E8_iff_mulG_invG (x : Vec8) : is2E8 x ↔ mulG (invG x) = x := by
  constructor
  · intro hx
    cases x with | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
    dsimp only [] at hx1 hx2 hx3 hx4 hx5 hx6 hx7
    simp only [Vec8.sum] at hxs
    have c0 : 4 * x0 / 4 = x0 := Int.mul_ediv_cancel_left x0 (by decide : (4 : Int) ≠ 0)
    have c2 := int_sub_div2_mul2 hx1
    have c3 := int_sub_div2_mul2 hx5
    have c4 := int_sub_div2_mul2 hx2
    have c5 := int_sub_div2_mul2 hx6
    have c6 := int_sub_div2_mul2 hx3
    have c7 := int_sub_div2_mul2 hx7
    have hnum4 : (5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7) % 4 = 0 := by
      -- Express as sum(x) + 4*x0 - 2*((x1-x0)+(x2-x0)+(x3-x0)+(x5-x0)+(x6-x0)+(x7-x0)) - 12*x0
      have heq : 5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7 =
          (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + 4 * (-2 * x0) -
          (2 * (x1 - x0) + 2 * (x2 - x0) + 2 * (x3 - x0) + 2 * (x5 - x0) + 2 * (x6 - x0) + 2 * (x7 - x0)) := by
        let vx : Vec8 := ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
        have hl : 5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7 =
            Vec8.dot ⟨5, -1, -1, -1, 1, -1, -1, -1⟩ vx := by
          simp only [Vec8.dot, vx, Int.one_mul, Int.neg_mul, Int.sub_eq_add_neg]
        have hr1 : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 =
            Vec8.dot ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ vx := by
          simp only [Vec8.dot, vx, Int.one_mul]
        have hr2 : 4 * (-2 * x0) = Vec8.dot ⟨-8, 0, 0, 0, 0, 0, 0, 0⟩ vx := by
          simp only [Vec8.dot, vx, Int.zero_mul, Int.add_zero, ← Int.mul_assoc]; rfl
        have hr3 : 2 * (x1 - x0) + 2 * (x2 - x0) + 2 * (x3 - x0) + 2 * (x5 - x0) + 2 * (x6 - x0) + 2 * (x7 - x0) =
            Vec8.dot ⟨-12, 2, 2, 2, 0, 2, 2, 2⟩ vx := by
          have d : ∀ a : Int, 2 * (a - x0) = -2 * x0 + 2 * a := by
            intro a; rw [Int.mul_sub, Int.sub_eq_add_neg, Int.add_comm, Int.neg_mul]
          rw [d x1, d x2, d x3, d x5, d x6, d x7]
          have hpair : ∀ a b : Int, (-2 * x0 + 2 * a) + (-2 * x0 + 2 * b) = (-2 * x0 + -2 * x0) + 2 * a + 2 * b := by
            intro a b
            rw [Int.add_assoc (-2 * x0) (2 * a), Int.add_left_comm (2 * a) (-2 * x0) (2 * b),
                ← Int.add_assoc (-2 * x0) (-2 * x0), ← Int.add_assoc]
          have h01 : -2 * x0 + 2 * x1 = Vec8.dot ⟨-2, 2, 0, 0, 0, 0, 0, 0⟩ vx := by simp [Vec8.dot, vx]
          have h02 : -2 * x0 + 2 * x2 = Vec8.dot ⟨-2, 0, 2, 0, 0, 0, 0, 0⟩ vx := by simp [Vec8.dot, vx]
          have h03 : -2 * x0 + 2 * x3 = Vec8.dot ⟨-2, 0, 0, 2, 0, 0, 0, 0⟩ vx := by simp [Vec8.dot, vx]
          have h05 : -2 * x0 + 2 * x5 = Vec8.dot ⟨-2, 0, 0, 0, 0, 2, 0, 0⟩ vx := by simp [Vec8.dot, vx]
          have h06 : -2 * x0 + 2 * x6 = Vec8.dot ⟨-2, 0, 0, 0, 0, 0, 2, 0⟩ vx := by simp [Vec8.dot, vx]
          have h07 : -2 * x0 + 2 * x7 = Vec8.dot ⟨-2, 0, 0, 0, 0, 0, 0, 2⟩ vx := by simp [Vec8.dot, vx]
          rw [h01, h02, h03, h05, h06, h07,
              dot_add_left, dot_add_left, dot_add_left, dot_add_left, dot_add_left]
          rfl
        rw [hl, hr1, hr2, hr3, dot_add_left, dot_sub_left]
        rfl
      rw [heq]
      have hd1 : (2 * (x1 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx1), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hd2 : (2 * (x2 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx2), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hd3 : (2 * (x3 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx3), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hd5 : (2 * (x5 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx5), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hd6 : (2 * (x6 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx6), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hd7 : (2 * (x7 - x0)) % 4 = 0 := by
        rw [int_eq_mul_ediv_of_emod_zero (int_sub_emod2_zero hx7), ← Int.mul_assoc]; exact Int.mul_emod_right 4 _
      have hsub4 : (2 * (x1 - x0) + 2 * (x2 - x0) + 2 * (x3 - x0) + 2 * (x5 - x0) + 2 * (x6 - x0) + 2 * (x7 - x0)) % 4 = 0 :=
        int_emod4_add_zero (int_emod4_add_zero (int_emod4_add_zero (int_emod4_add_zero (int_emod4_add_zero hd1 hd2) hd3) hd5) hd6) hd7
      rw [Int.sub_eq_add_neg]
      exact int_emod4_add_zero (int_emod4_add_zero hxs (Int.mul_emod_right 4 _)) (int_emod4_neg_zero hsub4)
    have c1 : 4 * ((5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7) / 4) =
        5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7 := (int_eq_mul_ediv_of_emod_zero hnum4).symm
    have hadd_sub : ∀ a : Int, x0 + (a - x0) = a := by
      intro a; rw [Int.add_comm, Int.sub_add_cancel]
    have hx4_eq : x0 + (5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7) +
        (x1 - x0) + (x5 - x0) + (x2 - x0) + (x6 - x0) + (x3 - x0) + (x7 - x0) = x4 := by
      let vx : Vec8 := ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
      have ha0 : x0 = Vec8.dot ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ vx := by simp [Vec8.dot, vx]
      have ha1 : 5 * x0 - x1 - x2 - x3 + x4 - x5 - x6 - x7 =
          Vec8.dot ⟨5, -1, -1, -1, 1, -1, -1, -1⟩ vx := by
        simp only [Vec8.dot, vx, Int.one_mul, Int.neg_mul, Int.sub_eq_add_neg]
      have hb1 : x1 - x0 = Vec8.dot ⟨-1, 1, 0, 0, 0, 0, 0, 0⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      have hb5 : x5 - x0 = Vec8.dot ⟨-1, 0, 0, 0, 0, 1, 0, 0⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      have hb2 : x2 - x0 = Vec8.dot ⟨-1, 0, 1, 0, 0, 0, 0, 0⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      have hb6 : x6 - x0 = Vec8.dot ⟨-1, 0, 0, 0, 0, 0, 1, 0⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      have hb3 : x3 - x0 = Vec8.dot ⟨-1, 0, 0, 1, 0, 0, 0, 0⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      have hb7 : x7 - x0 = Vec8.dot ⟨-1, 0, 0, 0, 0, 0, 0, 1⟩ vx := by
        simp [Vec8.dot, vx, Int.sub_eq_add_neg, Int.add_comm]
      rw [hb1, hb5, hb2, hb6, hb3, hb7, ha1, ha0,
          dot_add_left, dot_add_left, dot_add_left, dot_add_left,
          dot_add_left, dot_add_left, dot_add_left]
      have hc : Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add (Vec8.add
          ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨5, -1, -1, -1, 1, -1, -1, -1⟩)
          ⟨-1, 1, 0, 0, 0, 0, 0, 0⟩) ⟨-1, 0, 0, 0, 0, 1, 0, 0⟩)
          ⟨-1, 0, 1, 0, 0, 0, 0, 0⟩) ⟨-1, 0, 0, 0, 0, 0, 1, 0⟩)
          ⟨-1, 0, 0, 1, 0, 0, 0, 0⟩) ⟨-1, 0, 0, 0, 0, 0, 0, 1⟩ =
          ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by decide
      rw [hc]
      simp [Vec8.dot, vx]
    simp only [invG, div4Vec, mulGInv4, mulG, Vec8.mk.injEq]
    rw [c0, c1, c2, c3, c4, c5, c6, c7]
    exact ⟨rfl, hadd_sub x1, hadd_sub x2, hadd_sub x3, hx4_eq,
           hadd_sub x5, hadd_sub x6, hadd_sub x7⟩
  · intro heq
    rw [← heq]
    exact mulG_is2E8 (invG x)

/-! ### Conway-Sloane Two-Coset Parity-Flip Nearest-Point Decoder for `2E_8` -/

/-- Closest even integer `2 * z` to `y / s` (`s > 0`): `z = floor((y + s) / (2 * s))`. -/
def nearestHalfInt (s y : Int) : Int := (y + s) / (2 * s)

/-- Alternate even integer half-coordinate when parity flip is needed. -/
def altHalfInt (s y : Int) : Int :=
  let z := nearestHalfInt s y
  if y ≥ 2 * s * z then z + 1 else z - 1

/-- Residual `|y - 2*s*z|` whose maximizer minimizes the parity-flip squared-distance penalty. -/
def residualAbs (s y : Int) : Nat :=
  let z := nearestHalfInt s y
  (y - 2 * s * z).natAbs

/-- Index `k ∈ {0..7}` maximizing `residualAbs s (y_i)` (lowest index wins ties). -/
def flipIndex (s : Int) (y : Vec8) : Nat :=
  let r0 := residualAbs s y.x0
  let r1 := residualAbs s y.x1
  let r2 := residualAbs s y.x2
  let r3 := residualAbs s y.x3
  let r4 := residualAbs s y.x4
  let r5 := residualAbs s y.x5
  let r6 := residualAbs s y.x6
  let r7 := residualAbs s y.x7
  let p1 := if r1 > r0 then (1, r1) else (0, r0)
  let p2 := if r2 > p1.2 then (2, r2) else p1
  let p3 := if r3 > p2.2 then (3, r3) else p2
  let p4 := if r4 > p3.2 then (4, r4) else p3
  let p5 := if r5 > p4.2 then (5, r5) else p4
  let p6 := if r6 > p5.2 then (6, r6) else p5
  let p7 := if r7 > p6.2 then (7, r7) else p6
  p7.1

/-- Exact Conway-Sloane nearest-point decoder onto even coset `2D_8` for scaled vector `y / s`. -/
def decode2D8Scaled (s : Int) (y : Vec8) : Vec8 :=
  let z0 := nearestHalfInt s y.x0
  let z1 := nearestHalfInt s y.x1
  let z2 := nearestHalfInt s y.x2
  let z3 := nearestHalfInt s y.x3
  let z4 := nearestHalfInt s y.x4
  let z5 := nearestHalfInt s y.x5
  let z6 := nearestHalfInt s y.x6
  let z7 := nearestHalfInt s y.x7
  let base : Vec8 := ⟨2 * z0, 2 * z1, 2 * z2, 2 * z3, 2 * z4, 2 * z5, 2 * z6, 2 * z7⟩
  if (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7) % 2 = 0 then
    base
  else
    match flipIndex s y with
    | 0 => { base with x0 := 2 * altHalfInt s y.x0 }
    | 1 => { base with x1 := 2 * altHalfInt s y.x1 }
    | 2 => { base with x2 := 2 * altHalfInt s y.x2 }
    | 3 => { base with x3 := 2 * altHalfInt s y.x3 }
    | 4 => { base with x4 := 2 * altHalfInt s y.x4 }
    | 5 => { base with x5 := 2 * altHalfInt s y.x5 }
    | 6 => { base with x6 := 2 * altHalfInt s y.x6 }
    | _ => { base with x7 := 2 * altHalfInt s y.x7 }

/-- Exact Conway-Sloane two-coset nearest-point decoder onto `2E_8 = 2D_8 ∪ (2D_8 + 1)` for `y / s`. -/
def decode2E8Scaled (s : Int) (y : Vec8) : Vec8 :=
  let c0 := decode2D8Scaled s y
  let yShift := Vec8.sub y (Vec8.scale s Vec8.ones)
  let c1 := Vec8.add (decode2D8Scaled s yShift) Vec8.ones
  if Vec8.distSqScaled s y c0 ≤ Vec8.distSqScaled s y c1 then c0 else c1

/-! ### Coordinate-Level Distance Lemmas for Conway-Sloane Optimality (Zero `Classical.choice`) -/

private theorem coord_residual_bounds (s y : Int) (hs : 0 < s) :
    -s ≤ y - 2 * s * nearestHalfInt s y ∧ y - 2 * s * nearestHalfInt s y < s := by
  unfold nearestHalfInt
  have h2s_pos : 0 < 2 * s := Int.mul_pos (by decide) hs
  have h2s_ne : 2 * s ≠ 0 := Int.ne_of_gt h2s_pos
  have hdiv := Int.mul_ediv_add_emod (y + s) (2 * s)
  have hge := Int.emod_nonneg (y + s) h2s_ne
  have hlt := Int.emod_lt_of_pos (y + s) h2s_pos
  -- y - 2*s*z = (y + s) % (2*s) - s
  have heq : y - 2 * s * ((y + s) / (2 * s)) = (y + s) % (2 * s) - s := by
    have h1 : (y + s) - 2 * s * ((y + s) / (2 * s)) = (y + s) % (2 * s) := by
      have hcomm : (y + s) % (2 * s) + 2 * s * ((y + s) / (2 * s)) = y + s := by
        rw [Int.add_comm]; exact hdiv
      have := Int.add_sub_cancel ((y + s) % (2 * s)) (2 * s * ((y + s) / (2 * s)))
      rw [hcomm] at this; exact this
    have h2 : y - 2 * s * ((y + s) / (2 * s)) = ((y + s) - 2 * s * ((y + s) / (2 * s))) - s := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [Int.add_right_comm (y + s) (-(2 * s * ((y + s) / (2 * s)))) (-s)]
      rw [Int.add_assoc y s (-s), Int.add_right_neg, Int.add_zero]
    rw [h2, h1]
  rw [heq]
  refine ⟨?_, ?_⟩
  · have := Int.sub_le_sub_right hge s
    rw [Int.zero_sub] at this; exact this
  · have h2s : 2 * s - s = s := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [h11, Int.add_mul, Int.one_mul, Int.add_sub_cancel]
    have := Int.sub_lt_sub_right hlt s
    rw [h2s] at this; exact this

private theorem sq_le_of_abs_le {a b : Int} (h : a.natAbs ≤ b.natAbs) : a * a ≤ b * b := by
  have ha : a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
    cases a with
    | ofNat n => simp [Int.natAbs]
    | negSucc n => rfl
  have hb : b * b = ((b.natAbs * b.natAbs : Nat) : Int) := by
    cases b with
    | ofNat n => simp [Int.natAbs]
    | negSucc n => rfl
  rw [ha, hb]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul h h)

private theorem mul_two_s (s z : Int) : s * (2 * z) = 2 * s * z := by
  rw [Int.mul_left_comm, Int.mul_assoc]

private theorem int_sub_nonpos_of_le {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := Int.sub_le_sub_right h b
  rw [Int.sub_self] at h1
  exact h1

private theorem int_add_ge_of_ne_cases {z w : Int} (hne : w ≠ z) :
    z + 1 ≤ w ∨ w ≤ z - 1 := by
  if hlt : z < w then
    exact Or.inl hlt
  else
    have hle : w ≤ z := Int.le_of_not_gt hlt
    have hlt2 : w < z := by
      if h : w < z then exact h
      else exact False.elim (hne (Int.le_antisymm hle (Int.le_of_not_gt h)))
    have h1 : w + 1 ≤ z := hlt2
    have h2 := Int.sub_le_sub_right h1 1
    rw [Int.add_sub_cancel] at h2
    exact Or.inr h2

private theorem coord_nearest_le (s y w : Int) (hs : 0 < s) :
    (y - s * (2 * nearestHalfInt s y)) * (y - s * (2 * nearestHalfInt s y)) ≤
    (y - s * (2 * w)) * (y - s * (2 * w)) := by
  have ⟨hlo, hhi⟩ := coord_residual_bounds s y hs
  rw [mul_two_s s (nearestHalfInt s y), mul_two_s s w]
  apply sq_le_of_abs_le
  if hw : w = nearestHalfInt s y then
    subst hw; exact Nat.le_refl _
  else
    apply Int.ofNat_le.mp
    have hleft : ((y - 2 * s * nearestHalfInt s y).natAbs : Int) ≤ s :=
      int_natAbs_le_of_bounds hlo (Int.le_of_lt hhi)
    have h2s_nn : 0 ≤ 2 * s := Int.le_of_lt (Int.mul_pos (by decide) hs)
    rcases int_add_ge_of_ne_cases hw with hgt | hlt
    · have hmul := Int.mul_le_mul_of_nonneg_left hgt h2s_nn
      rw [Int.mul_add, Int.mul_one] at hmul
      -- 2*s*w - y >= 2*s*z + 2*s - y = 2*s - (y - 2*s*z) >= s
      have hdiff : s ≤ 2 * s * w - y := by
        have h1 : 2 * s * nearestHalfInt s y + 2 * s - y ≤ 2 * s * w - y :=
          Int.sub_le_sub_right hmul y
        have h2 : 2 * s * nearestHalfInt s y + 2 * s - y = 2 * s - (y - 2 * s * nearestHalfInt s y) := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
          rw [Int.add_comm (2 * s * nearestHalfInt s y) (2 * s), Int.add_assoc,
              Int.add_comm (2 * s * nearestHalfInt s y) (-y)]
        have h3 : s ≤ 2 * s - (y - 2 * s * nearestHalfInt s y) := by
          have h2s : 2 * s - s = s := by
            have h11 : (2 : Int) = 1 + 1 := rfl
            rw [h11, Int.add_mul, Int.one_mul, Int.add_sub_cancel]
          have := Int.sub_le_sub_left (Int.le_of_lt hhi) (2 * s)
          rw [h2s] at this; exact this
        exact Int.le_trans h3 (by rw [← h2]; exact h1)
      have hneg_eq : -(y - 2 * s * w) = 2 * s * w - y := Int.neg_sub y (2 * s * w)
      exact Int.le_trans hleft (Int.le_trans hdiff (by rw [← hneg_eq]; exact int_neg_le_natAbs _))
    · have hmul := Int.mul_le_mul_of_nonneg_left hlt h2s_nn
      rw [Int.mul_sub, Int.mul_one] at hmul
      -- y - 2*s*w >= y - (2*s*z - 2*s) = (y - 2*s*z) + 2*s >= s
      have hdiff : s ≤ y - 2 * s * w := by
        have h1 : y - (2 * s * nearestHalfInt s y - 2 * s) ≤ y - 2 * s * w :=
          Int.sub_le_sub_left hmul y
        have h2 : y - (2 * s * nearestHalfInt s y - 2 * s) = (y - 2 * s * nearestHalfInt s y) + 2 * s := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
        have h3 : s ≤ (y - 2 * s * nearestHalfInt s y) + 2 * s := by
          have h2s : -s + 2 * s = s := by
            have h11 : (2 : Int) = 1 + 1 := rfl
            rw [h11, Int.add_mul, Int.one_mul, ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
          have := Int.add_le_add_right hlo (2 * s)
          rw [h2s] at this; exact this
        exact Int.le_trans h3 (by rw [← h2]; exact h1)
      exact Int.le_trans hleft (Int.le_trans hdiff (int_le_natAbs _))

private theorem sub_add_cancel3 (a b c : Int) : a + b + c - a = b + c := by
  rw [Int.add_comm a b, Int.add_assoc b a c, Int.add_comm a c, ← Int.add_assoc b c a, Int.add_sub_cancel]

private theorem sq_sub_2s (d s : Int) :
    (d - 2 * s) * (d - 2 * s) - d * d = 4 * s * (s - d) := by
  have hexp := RatQ.int_sub_sq_expand d (2 * s)
  have h1 : 2 * d * (2 * s) = 4 * s * d := by
    have h22 : (4 : Int) = 2 * 2 := rfl
    rw [h22, Int.mul_assoc 2 d (2 * s), Int.mul_left_comm d 2 s, ← Int.mul_assoc 2 2 (d * s),
        ← Int.mul_assoc (2 * 2) d s, Int.mul_right_comm (2 * 2) d s]
  have h2 : 2 * s * (2 * s) = 4 * s * s := by
    have h22 : (4 : Int) = 2 * 2 := rfl
    rw [h22, Int.mul_assoc 2 s (2 * s), Int.mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s),
        ← Int.mul_assoc (2 * 2) s s]
  have hsub_add : d * d + 4 * s * s - 4 * s * d = d * d + 4 * s * s + -(4 * s * d) := Int.sub_eq_add_neg
  rw [hexp, h1, h2, Int.mul_sub, hsub_add, sub_add_cancel3, ← Int.sub_eq_add_neg]

private theorem sq_add_2s (d s : Int) :
    (d + 2 * s) * (d + 2 * s) - d * d = 4 * s * (s + d) := by
  have hexp : (d + 2 * s) * (d + 2 * s) = d * d + 4 * s * s + 4 * s * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : d * (2 * s) = 2 * s * d := Int.mul_comm d (2 * s)
    have h2 : 2 * s * (2 * s) = 4 * s * s := by
      have h22 : (4 : Int) = 2 * 2 := rfl
      rw [h22, Int.mul_assoc 2 s (2 * s), Int.mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s),
          ← Int.mul_assoc (2 * 2) s s]
    have h3 : 2 * s * d + 2 * s * d = 4 * s * d := by
      have h42 : (4 : Int) = 2 + 2 := rfl
      rw [h42, Int.add_mul, Int.add_mul]
    rw [h1, h2, Int.add_assoc (d * d) (2 * s * d),
        ← Int.add_assoc (2 * s * d) (2 * s * d) (4 * s * s), h3,
        Int.add_comm (4 * s * d) (4 * s * s), ← Int.add_assoc (d * d) (4 * s * s)]
  rw [hexp, Int.mul_add, sub_add_cancel3]

private theorem coord_alt_delta (s y : Int) (hs : 0 < s) :
    (y - s * (2 * altHalfInt s y)) * (y - s * (2 * altHalfInt s y)) -
    (y - s * (2 * nearestHalfInt s y)) * (y - s * (2 * nearestHalfInt s y)) =
    4 * s * (s - (residualAbs s y : Int)) := by
  have _ := hs
  unfold altHalfInt residualAbs
  dsimp only
  if hge : y ≥ 2 * s * nearestHalfInt s y then
    simp only [hge, ↓reduceIte]
    have hmula : s * (2 * (nearestHalfInt s y + 1)) = 2 * s * nearestHalfInt s y + 2 * s := by
      rw [mul_two_s, Int.mul_add, Int.mul_one]
    rw [mul_two_s s (nearestHalfInt s y), hmula]
    have hnn : 0 ≤ y - 2 * s * nearestHalfInt s y := Int.sub_nonneg.mpr hge
    rw [int_natAbs_eq_of_nonneg hnn]
    have hsub : y - (2 * s * nearestHalfInt s y + 2 * s) = (y - 2 * s * nearestHalfInt s y) - 2 * s := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    rw [hsub]
    exact sq_sub_2s (y - 2 * s * nearestHalfInt s y) s
  else
    simp only [hge, ↓reduceIte]
    have hmula : s * (2 * (nearestHalfInt s y - 1)) = 2 * s * nearestHalfInt s y - 2 * s := by
      rw [mul_two_s, Int.mul_sub, Int.mul_one]
    rw [mul_two_s s (nearestHalfInt s y), hmula]
    have hlt : y < 2 * s * nearestHalfInt s y := Int.lt_of_not_ge hge
    have hle0 : y - 2 * s * nearestHalfInt s y ≤ 0 :=
      int_sub_nonpos_of_le (Int.le_of_lt hlt)
    rw [int_natAbs_eq_neg_of_le_zero hle0, Int.sub_neg]
    have hsub : y - (2 * s * nearestHalfInt s y - 2 * s) = (y - 2 * s * nearestHalfInt s y) + 2 * s := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
    rw [hsub]
    exact sq_add_2s (y - 2 * s * nearestHalfInt s y) s

private theorem coord_neq_ge_alt (s y w : Int) (hs : 0 < s) (hne : w ≠ nearestHalfInt s y) :
    (y - s * (2 * altHalfInt s y)) * (y - s * (2 * altHalfInt s y)) ≤
    (y - s * (2 * w)) * (y - s * (2 * w)) := by
  have ⟨hlo, hhi⟩ := coord_residual_bounds s y hs
  unfold altHalfInt
  dsimp only
  rw [mul_two_s s w]
  apply sq_le_of_abs_le
  apply Int.ofNat_le.mp
  have h2s_nn : 0 ≤ 2 * s := Int.le_of_lt (Int.mul_pos (by decide) hs)
  if hge : y ≥ 2 * s * nearestHalfInt s y then
    simp only [hge, ↓reduceIte]
    have hmula : s * (2 * (nearestHalfInt s y + 1)) = 2 * s * nearestHalfInt s y + 2 * s := by
      rw [mul_two_s, Int.mul_add, Int.mul_one]
    rw [hmula]
    have hle0 : y - (2 * s * nearestHalfInt s y + 2 * s) ≤ 0 := by
      have h1 : y < 2 * s * nearestHalfInt s y + s := by
        have := Int.add_lt_add_right hhi (2 * s * nearestHalfInt s y)
        rw [Int.sub_add_cancel, Int.add_comm] at this; exact this
      have h2 : 2 * s * nearestHalfInt s y + s ≤ 2 * s * nearestHalfInt s y + 2 * s :=
        Int.add_le_add_left (by
          have h11 : (2 : Int) = 1 + 1 := rfl
          rw [h11, Int.add_mul, Int.one_mul]
          exact Int.le_add_of_nonneg_right (Int.le_of_lt hs)) _
      exact int_sub_nonpos_of_le (Int.le_of_lt (Int.lt_of_lt_of_le h1 h2))
    rw [int_natAbs_eq_neg_of_le_zero hle0, Int.neg_sub]
    rcases int_add_ge_of_ne_cases hne with hgt | hlt
    · have hmul := Int.mul_le_mul_of_nonneg_left hgt h2s_nn
      rw [Int.mul_add, Int.mul_one] at hmul
      have h1 : 2 * s * nearestHalfInt s y + 2 * s - y ≤ 2 * s * w - y := Int.sub_le_sub_right hmul y
      have hneg : -(y - 2 * s * w) = 2 * s * w - y := Int.neg_sub y (2 * s * w)
      exact Int.le_trans h1 (by rw [← hneg]; exact int_neg_le_natAbs _)
    · have hmul := Int.mul_le_mul_of_nonneg_left hlt h2s_nn
      rw [Int.mul_sub, Int.mul_one] at hmul
      have h1 : 2 * s * nearestHalfInt s y + 2 * s - y ≤ y - (2 * s * nearestHalfInt s y - 2 * s) := by
        have h2y := RatQ.int_add_le_add hge hge
        have hdiff : (y - (2 * s * nearestHalfInt s y - 2 * s)) - (2 * s * nearestHalfInt s y + 2 * s - y) =
            (y + y) - (2 * s * nearestHalfInt s y + 2 * s * nearestHalfInt s y) := by
          let v : Vec8 := ⟨y, 2 * s * nearestHalfInt s y, 2 * s, 0, 0, 0, 0, 0⟩
          have a1 : y - (2 * s * nearestHalfInt s y - 2 * s) = Vec8.dot ⟨1, -1, 1, 0, 0, 0, 0, 0⟩ v := by
            simp [Vec8.dot, v, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
          have a2 : 2 * s * nearestHalfInt s y + 2 * s - y = Vec8.dot ⟨-1, 1, 1, 0, 0, 0, 0, 0⟩ v := by
            simp [Vec8.dot, v, Int.sub_eq_add_neg, Int.add_comm, Int.add_left_comm]
          have a3 : (y + y) - (2 * s * nearestHalfInt s y + 2 * s * nearestHalfInt s y) =
              Vec8.dot ⟨2, -2, 0, 0, 0, 0, 0, 0⟩ v := by
            have h2a : ∀ t : Int, (2 : Int) * t = t + t := by
              intro t; have h11 : (2 : Int) = 1 + 1 := rfl; rw [h11, Int.add_mul, Int.one_mul]
            have hm2a : ∀ t : Int, (-2 : Int) * t = -(t + t) := by
              intro t; have h11 : (-2 : Int) = -(2 : Int) := rfl; rw [h11, Int.neg_mul, h2a]
            simp [Vec8.dot, v, h2a, hm2a, Int.sub_eq_add_neg]
          rw [a1, a2, a3, dot_sub_left]; rfl
        exact Int.sub_nonneg.mp (by rw [hdiff]; exact Int.sub_nonneg.mpr h2y)
      have h2 : y - (2 * s * nearestHalfInt s y - 2 * s) ≤ y - 2 * s * w := Int.sub_le_sub_left hmul y
      exact Int.le_trans (Int.le_trans h1 h2) (int_le_natAbs _)
  else
    simp only [hge, ↓reduceIte]
    have hmula : s * (2 * (nearestHalfInt s y - 1)) = 2 * s * nearestHalfInt s y - 2 * s := by
      rw [mul_two_s, Int.mul_sub, Int.mul_one]
    rw [hmula]
    have hlt0 : y < 2 * s * nearestHalfInt s y := Int.lt_of_not_ge hge
    have hge0 : 0 ≤ y - (2 * s * nearestHalfInt s y - 2 * s) := by
      have h1 : 2 * s * nearestHalfInt s y - s ≤ y := by
        have := Int.add_le_add_right hlo (2 * s * nearestHalfInt s y)
        rw [Int.sub_add_cancel, Int.add_comm, ← Int.sub_eq_add_neg] at this; exact this
      have h2 : 2 * s * nearestHalfInt s y - 2 * s ≤ 2 * s * nearestHalfInt s y - s := by
        apply Int.sub_le_sub_left
        have h11 : (2 : Int) = 1 + 1 := rfl
        rw [h11, Int.add_mul, Int.one_mul]
        exact Int.le_add_of_nonneg_right (Int.le_of_lt hs)
      exact Int.sub_nonneg.mpr (Int.le_trans h2 h1)
    rw [int_natAbs_eq_of_nonneg hge0]
    rcases int_add_ge_of_ne_cases hne with hgt | hlt
    · have hmul := Int.mul_le_mul_of_nonneg_left hgt h2s_nn
      rw [Int.mul_add, Int.mul_one] at hmul
      have h1 : y - (2 * s * nearestHalfInt s y - 2 * s) ≤ 2 * s * nearestHalfInt s y + 2 * s - y := by
        have h2y := RatQ.int_add_le_add (Int.le_of_lt hlt0) (Int.le_of_lt hlt0)
        have hdiff : (2 * s * nearestHalfInt s y + 2 * s - y) - (y - (2 * s * nearestHalfInt s y - 2 * s)) =
            (2 * s * nearestHalfInt s y + 2 * s * nearestHalfInt s y) - (y + y) := by
          let v : Vec8 := ⟨y, 2 * s * nearestHalfInt s y, 2 * s, 0, 0, 0, 0, 0⟩
          have a1 : 2 * s * nearestHalfInt s y + 2 * s - y = Vec8.dot ⟨-1, 1, 1, 0, 0, 0, 0, 0⟩ v := by
            simp [Vec8.dot, v, Int.sub_eq_add_neg, Int.add_comm, Int.add_left_comm]
          have a2 : y - (2 * s * nearestHalfInt s y - 2 * s) = Vec8.dot ⟨1, -1, 1, 0, 0, 0, 0, 0⟩ v := by
            simp [Vec8.dot, v, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
          have a3 : (2 * s * nearestHalfInt s y + 2 * s * nearestHalfInt s y) - (y + y) =
              Vec8.dot ⟨-2, 2, 0, 0, 0, 0, 0, 0⟩ v := by
            have h2a : ∀ t : Int, (2 : Int) * t = t + t := by
              intro t; have h11 : (2 : Int) = 1 + 1 := rfl; rw [h11, Int.add_mul, Int.one_mul]
            have hm2a : ∀ t : Int, (-2 : Int) * t = -(t + t) := by
              intro t; have h11 : (-2 : Int) = -(2 : Int) := rfl; rw [h11, Int.neg_mul, h2a]
            simp [Vec8.dot, v, h2a, hm2a, Int.sub_eq_add_neg, Int.add_comm]
          rw [a1, a2, a3, dot_sub_left]; rfl
        exact Int.sub_nonneg.mp (by rw [hdiff]; exact Int.sub_nonneg.mpr h2y)
      have h2 : 2 * s * nearestHalfInt s y + 2 * s - y ≤ 2 * s * w - y := Int.sub_le_sub_right hmul y
      have hneg : -(y - 2 * s * w) = 2 * s * w - y := Int.neg_sub y (2 * s * w)
      exact Int.le_trans (Int.le_trans h1 h2) (by rw [← hneg]; exact int_neg_le_natAbs _)
    · have hmul := Int.mul_le_mul_of_nonneg_left hlt h2s_nn
      rw [Int.mul_sub, Int.mul_one] at hmul
      have h2 : y - (2 * s * nearestHalfInt s y - 2 * s) ≤ y - 2 * s * w := Int.sub_le_sub_left hmul y
      exact Int.le_trans h2 (int_le_natAbs _)

private theorem flip_delta_le (s y1 y2 : Int) (hs : 0 < s)
    (hge : residualAbs s y1 ≥ residualAbs s y2) :
    4 * s * (s - (residualAbs s y1 : Int)) ≤ 4 * s * (s - (residualAbs s y2 : Int)) := by
  exact Int.mul_le_mul_of_nonneg_left
    (Int.sub_le_sub_left (Int.ofNat_le.mpr hge) s)
    (Int.mul_nonneg (by decide) (Int.le_of_lt hs))

private theorem argmax_step {i : Nat} {v : Nat} {p : Nat × Nat} {f : Nat → Nat}
    (hp_val : p.2 = f p.1) (hp_lt : p.1 < i) (hv : v = f i)
    (hp_max : ∀ j : Nat, j < i → f j ≤ p.2) :
    let q := if v > p.2 then (i, v) else p
    q.2 = f q.1 ∧ q.1 < i + 1 ∧ (∀ j : Nat, j < i + 1 → f j ≤ q.2) := by
  dsimp only
  split
  · rename_i hgt
    refine ⟨hv, Nat.lt_succ_self i, ?_⟩
    intro j hj
    if hjeq : j = i then
      subst hjeq; rw [hv]; exact Nat.le_refl _
    else
      exact Nat.le_trans (hp_max j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq)) (Nat.le_of_lt hgt)
  · rename_i hle
    have hle' : v ≤ p.2 := Nat.le_of_not_gt hle
    refine ⟨hp_val, Nat.lt_trans hp_lt (Nat.lt_succ_self i), ?_⟩
    intro j hj
    if hjeq : j = i then
      subst hjeq; rw [← hv]; exact hle'
    else
      exact hp_max j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq)

private def resAt (s : Int) (y : Vec8) : Nat → Nat
  | 0 => residualAbs s y.x0
  | 1 => residualAbs s y.x1
  | 2 => residualAbs s y.x2
  | 3 => residualAbs s y.x3
  | 4 => residualAbs s y.x4
  | 5 => residualAbs s y.x5
  | 6 => residualAbs s y.x6
  | _ => residualAbs s y.x7

private theorem flipIndex_spec (s : Int) (y : Vec8) :
    flipIndex s y < 8 ∧ ∀ j : Nat, j < 8 → resAt s y j ≤ resAt s y (flipIndex s y) := by
  unfold flipIndex
  dsimp only
  have h0 : (0, residualAbs s y.x0).2 = resAt s y (0, residualAbs s y.x0).1 ∧
            (0, residualAbs s y.x0).1 < 1 ∧
            ∀ j : Nat, j < 1 → resAt s y j ≤ (0, residualAbs s y.x0).2 := by
    refine ⟨rfl, Nat.zero_lt_one, ?_⟩
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst hj0; exact Nat.le_refl _
  have h1 := argmax_step (i := 1) (v := residualAbs s y.x1) (f := resAt s y) h0.1 h0.2.1 rfl h0.2.2
  have h2 := argmax_step (i := 2) (v := residualAbs s y.x2) (f := resAt s y) h1.1 h1.2.1 rfl h1.2.2
  have h3 := argmax_step (i := 3) (v := residualAbs s y.x3) (f := resAt s y) h2.1 h2.2.1 rfl h2.2.2
  have h4 := argmax_step (i := 4) (v := residualAbs s y.x4) (f := resAt s y) h3.1 h3.2.1 rfl h3.2.2
  have h5 := argmax_step (i := 5) (v := residualAbs s y.x5) (f := resAt s y) h4.1 h4.2.1 rfl h4.2.2
  have h6 := argmax_step (i := 6) (v := residualAbs s y.x6) (f := resAt s y) h5.1 h5.2.1 rfl h5.2.2
  have h7 := argmax_step (i := 7) (v := residualAbs s y.x7) (f := resAt s y) h6.1 h6.2.1 rfl h6.2.2
  refine ⟨h7.2.1, ?_⟩
  intro j hj
  rw [← h7.1]
  exact h7.2.2 j hj

private theorem is2D8_of_even_sum (z0 z1 z2 z3 z4 z5 z6 z7 : Int)
    (heven : (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7) % 2 = 0) :
    is2D8 ⟨2 * z0, 2 * z1, 2 * z2, 2 * z3, 2 * z4, 2 * z5, 2 * z6, 2 * z7⟩ := by
  simp only [is2D8, sameParity8, Vec8.sum, Int.mul_emod_right]
  refine ⟨trivial, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  have hfac : 2 * z0 + 2 * z1 + 2 * z2 + 2 * z3 + 2 * z4 + 2 * z5 + 2 * z6 + 2 * z7 =
      2 * (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7) := by simp only [Int.mul_add]
  rcases int_exists_mul_of_emod_zero heven with ⟨q, hq⟩
  rw [hfac, hq, ← Int.mul_assoc]
  exact Int.mul_emod_right 4 _

private theorem odd_plus_pm1_even {S : Int} (hodd : ¬ S % 2 = 0) {d : Int} (hd : d = 1 ∨ d = -1) :
    (S + d) % 2 = 0 := by
  have h1 : S % 2 = 1 := by
    rcases int_emod2_cases S with h0 | h1
    · exact False.elim (hodd h0)
    · exact h1
  rw [Int.add_emod, h1]
  rcases hd with rfl | rfl <;> decide

private theorem sum8_add_slot (a0 a1 a2 a3 a4 a5 a6 a7 d : Int) (k : Fin 8) :
    (match k with
     | ⟨0, _⟩ => (a0 + d) + a1 + a2 + a3 + a4 + a5 + a6 + a7
     | ⟨1, _⟩ => a0 + (a1 + d) + a2 + a3 + a4 + a5 + a6 + a7
     | ⟨2, _⟩ => a0 + a1 + (a2 + d) + a3 + a4 + a5 + a6 + a7
     | ⟨3, _⟩ => a0 + a1 + a2 + (a3 + d) + a4 + a5 + a6 + a7
     | ⟨4, _⟩ => a0 + a1 + a2 + a3 + (a4 + d) + a5 + a6 + a7
     | ⟨5, _⟩ => a0 + a1 + a2 + a3 + a4 + (a5 + d) + a6 + a7
     | ⟨6, _⟩ => a0 + a1 + a2 + a3 + a4 + a5 + (a6 + d) + a7
     | ⟨7, _⟩ => a0 + a1 + a2 + a3 + a4 + a5 + a6 + (a7 + d)) =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) + d := by
  match k with
  | ⟨0, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 d 0 0 0 0 0 0 0; simp only [Int.add_zero] at h; exact h.symm
  | ⟨1, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 d 0 0 0 0 0 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨2, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 d 0 0 0 0 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨3, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 0 d 0 0 0 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨4, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 0 0 d 0 0 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨5, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 0 0 0 d 0 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨6, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 0 0 0 0 d 0; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm
  | ⟨7, _⟩ => have h := add8_add8 a0 a1 a2 a3 a4 a5 a6 a7 0 0 0 0 0 0 0 d; simp only [Int.add_zero, Int.zero_add] at h; exact h.symm

/-- Theorem 17: Conway-Sloane even-coset decoder always outputs a valid `2D_8` lattice point. -/
theorem decode2D8_mem (s : Int) (y : Vec8) : is2D8 (decode2D8Scaled s y) := by
  unfold decode2D8Scaled
  dsimp only
  split
  · rename_i heven
    exact is2D8_of_even_sum _ _ _ _ _ _ _ _ heven
  · rename_i hodd
    have halt : ∀ a : Int, altHalfInt s a = nearestHalfInt s a + 1 ∨
                           altHalfInt s a = nearestHalfInt s a + (-1) := by
      intro a; unfold altHalfInt; dsimp only; split
      · exact Or.inl rfl
      · exact Or.inr Int.sub_eq_add_neg
    let z0 := nearestHalfInt s y.x0; let z1 := nearestHalfInt s y.x1
    let z2 := nearestHalfInt s y.x2; let z3 := nearestHalfInt s y.x3
    let z4 := nearestHalfInt s y.x4; let z5 := nearestHalfInt s y.x5
    let z6 := nearestHalfInt s y.x6; let z7 := nearestHalfInt s y.x7
    have hflip_sum : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 d : Int),
        (d = 1 ∨ d = -1) →
        (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) = (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7) + d →
        is2D8 ⟨2 * a0, 2 * a1, 2 * a2, 2 * a3, 2 * a4, 2 * a5, 2 * a6, 2 * a7⟩ := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 d hd heq
      apply is2D8_of_even_sum
      rw [heq]; exact odd_plus_pm1_even hodd hd
    cases flipIndex s y with
    | zero =>
      cases halt y.x0 with
      | inl h => exact hflip_sum _ z1 z2 z3 z4 z5 z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨0, by decide⟩)
      | inr h => exact hflip_sum _ z1 z2 z3 z4 z5 z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨0, by decide⟩)
    | succ k1 => cases k1 with
      | zero =>
        cases halt y.x1 with
        | inl h => exact hflip_sum z0 _ z2 z3 z4 z5 z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨1, by decide⟩)
        | inr h => exact hflip_sum z0 _ z2 z3 z4 z5 z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨1, by decide⟩)
      | succ k2 => cases k2 with
        | zero =>
          cases halt y.x2 with
          | inl h => exact hflip_sum z0 z1 _ z3 z4 z5 z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨2, by decide⟩)
          | inr h => exact hflip_sum z0 z1 _ z3 z4 z5 z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨2, by decide⟩)
        | succ k3 => cases k3 with
          | zero =>
            cases halt y.x3 with
            | inl h => exact hflip_sum z0 z1 z2 _ z4 z5 z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨3, by decide⟩)
            | inr h => exact hflip_sum z0 z1 z2 _ z4 z5 z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨3, by decide⟩)
          | succ k4 => cases k4 with
            | zero =>
              cases halt y.x4 with
              | inl h => exact hflip_sum z0 z1 z2 z3 _ z5 z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨4, by decide⟩)
              | inr h => exact hflip_sum z0 z1 z2 z3 _ z5 z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨4, by decide⟩)
            | succ k5 => cases k5 with
              | zero =>
                cases halt y.x5 with
                | inl h => exact hflip_sum z0 z1 z2 z3 z4 _ z6 z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨5, by decide⟩)
                | inr h => exact hflip_sum z0 z1 z2 z3 z4 _ z6 z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨5, by decide⟩)
              | succ k6 => cases k6 with
                | zero =>
                  cases halt y.x6 with
                  | inl h => exact hflip_sum z0 z1 z2 z3 z4 z5 _ z7 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨6, by decide⟩)
                  | inr h => exact hflip_sum z0 z1 z2 z3 z4 z5 _ z7 (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨6, by decide⟩)
                | succ _ =>
                  cases halt y.x7 with
                  | inl h => exact hflip_sum z0 z1 z2 z3 z4 z5 z6 _ 1 (Or.inl rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 1 ⟨7, by decide⟩)
                  | inr h => exact hflip_sum z0 z1 z2 z3 z4 z5 z6 _ (-1) (Or.inr rfl) (by rw [h]; exact sum8_add_slot z0 z1 z2 z3 z4 z5 z6 z7 (-1) ⟨7, by decide⟩)

/-- Theorem 18: Conway-Sloane two-coset decoder always outputs a valid `2E_8` lattice point. -/
theorem decode2E8_mem (s : Int) (y : Vec8) : is2E8 (decode2E8Scaled s y) := by
  unfold decode2E8Scaled
  dsimp only
  have h0 := decode2D8_mem s y
  have h1 := decode2D8_mem s (Vec8.sub y (Vec8.scale s Vec8.ones))
  split
  · exact ⟨h0.2.1, h0.2.2⟩
  · have hones : is2E8 Vec8.ones := by
      simp only [is2E8, sameParity8, Vec8.ones, Vec8.sum]
      exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, by decide⟩
    exact is2E8_add _ Vec8.ones ⟨h1.2.1, h1.2.2⟩ hones

private theorem sum8_replace_delta
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7)
    {del : Int} (j : Fin 8)
    (hj : match j with
          | ⟨0, _⟩ => a0 + del ≤ b0 | ⟨1, _⟩ => a1 + del ≤ b1
          | ⟨2, _⟩ => a2 + del ≤ b2 | ⟨3, _⟩ => a3 + del ≤ b3
          | ⟨4, _⟩ => a4 + del ≤ b4 | ⟨5, _⟩ => a5 + del ≤ b5
          | ⟨6, _⟩ => a6 + del ≤ b6 | ⟨7, _⟩ => a7 + del ≤ b7) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) + del ≤
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  rw [← sum8_add_slot a0 a1 a2 a3 a4 a5 a6 a7 del j]
  match j with
  | ⟨0, _⟩ => exact int_add8_le hj h1 h2 h3 h4 h5 h6 h7
  | ⟨1, _⟩ => exact int_add8_le h0 hj h2 h3 h4 h5 h6 h7
  | ⟨2, _⟩ => exact int_add8_le h0 h1 hj h3 h4 h5 h6 h7
  | ⟨3, _⟩ => exact int_add8_le h0 h1 h2 hj h4 h5 h6 h7
  | ⟨4, _⟩ => exact int_add8_le h0 h1 h2 h3 hj h5 h6 h7
  | ⟨5, _⟩ => exact int_add8_le h0 h1 h2 h3 h4 hj h6 h7
  | ⟨6, _⟩ => exact int_add8_le h0 h1 h2 h3 h4 h5 hj h7
  | ⟨7, _⟩ => exact int_add8_le h0 h1 h2 h3 h4 h5 h6 hj

private theorem sum8_add_slot_eq
    (a0 a1 a2 a3 a4 a5 a6 a7 alt : Int) (k : Fin 8) :
    (match k with
     | ⟨0, _⟩ => alt + a1 + a2 + a3 + a4 + a5 + a6 + a7
     | ⟨1, _⟩ => a0 + alt + a2 + a3 + a4 + a5 + a6 + a7
     | ⟨2, _⟩ => a0 + a1 + alt + a3 + a4 + a5 + a6 + a7
     | ⟨3, _⟩ => a0 + a1 + a2 + alt + a4 + a5 + a6 + a7
     | ⟨4, _⟩ => a0 + a1 + a2 + a3 + alt + a5 + a6 + a7
     | ⟨5, _⟩ => a0 + a1 + a2 + a3 + a4 + alt + a6 + a7
     | ⟨6, _⟩ => a0 + a1 + a2 + a3 + a4 + a5 + alt + a7
     | ⟨7, _⟩ => a0 + a1 + a2 + a3 + a4 + a5 + a6 + alt) =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) +
    (alt - match k with
           | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
           | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7) := by
  have hrep : ∀ (x y : Int), x + (y - x) = y := by
    intro x y; rw [Int.add_comm, Int.sub_add_cancel]
  rw [← sum8_add_slot a0 a1 a2 a3 a4 a5 a6 a7 _ k]
  match k with
  | ⟨0, _⟩ => rw [hrep]
  | ⟨1, _⟩ => rw [hrep]
  | ⟨2, _⟩ => rw [hrep]
  | ⟨3, _⟩ => rw [hrep]
  | ⟨4, _⟩ => rw [hrep]
  | ⟨5, _⟩ => rw [hrep]
  | ⟨6, _⟩ => rw [hrep]
  | ⟨7, _⟩ => rw [hrep]

/-- Theorem 19: Global nearest-point optimality of `decode2D8Scaled` over all `c ∈ 2D_8`. -/
theorem decode2D8_optimal (s : Int) (hs : 0 < s) (y c : Vec8) (hc : is2D8 c) :
    Vec8.distSqScaled s y (decode2D8Scaled s y) ≤ Vec8.distSqScaled s y c := by
  cases c with
  | mk c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases hc with ⟨hc0, ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩, hcsum⟩
    dsimp only [] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    simp only [Vec8.sum] at hcsum
    have e0 := int_eq_mul_ediv_of_emod_zero hc0
    have e1 := int_eq_mul_ediv_of_emod_zero (hc1.trans hc0)
    have e2 := int_eq_mul_ediv_of_emod_zero (hc2.trans hc0)
    have e3 := int_eq_mul_ediv_of_emod_zero (hc3.trans hc0)
    have e4 := int_eq_mul_ediv_of_emod_zero (hc4.trans hc0)
    have e5 := int_eq_mul_ediv_of_emod_zero (hc5.trans hc0)
    have e6 := int_eq_mul_ediv_of_emod_zero (hc6.trans hc0)
    have e7 := int_eq_mul_ediv_of_emod_zero (hc7.trans hc0)
    have hweven : (c0 / 2 + c1 / 2 + c2 / 2 + c3 / 2 + c4 / 2 + c5 / 2 + c6 / 2 + c7 / 2) % 2 = 0 := by
      have hfac : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 =
          2 * (c0 / 2 + c1 / 2 + c2 / 2 + c3 / 2 + c4 / 2 + c5 / 2 + c6 / 2 + c7 / 2) := by
        rw [e0, e1, e2, e3, e4, e5, e6, e7]
        simp only [Int.mul_add, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
      rw [hfac] at hcsum
      rcases int_exists_mul_of_emod_zero hcsum with ⟨t, ht⟩
      have h24 : 2 * (c0 / 2 + c1 / 2 + c2 / 2 + c3 / 2 + c4 / 2 + c5 / 2 + c6 / 2 + c7 / 2) =
          2 * (2 * t) := by
        rw [← Int.mul_assoc]; exact ht
      have hqeq := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h24
      rw [hqeq, Int.mul_emod_right]
    generalize hw0 : c0 / 2 = w0 at e0 hweven
    generalize hw1 : c1 / 2 = w1 at e1 hweven
    generalize hw2 : c2 / 2 = w2 at e2 hweven
    generalize hw3 : c3 / 2 = w3 at e3 hweven
    generalize hw4 : c4 / 2 = w4 at e4 hweven
    generalize hw5 : c5 / 2 = w5 at e5 hweven
    generalize hw6 : c6 / 2 = w6 at e6 hweven
    generalize hw7 : c7 / 2 = w7 at e7 hweven
    subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
    have n0 := coord_nearest_le s y.x0 w0 hs
    have n1 := coord_nearest_le s y.x1 w1 hs
    have n2 := coord_nearest_le s y.x2 w2 hs
    have n3 := coord_nearest_le s y.x3 w3 hs
    have n4 := coord_nearest_le s y.x4 w4 hs
    have n5 := coord_nearest_le s y.x5 w5 hs
    have n6 := coord_nearest_le s y.x6 w6 hs
    have n7 := coord_nearest_le s y.x7 w7 hs
    unfold decode2D8Scaled
    dsimp only
    split
    · simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
      exact int_add8_le n0 n1 n2 n3 n4 n5 n6 n7
    · rename_i hodd
      have hex : w0 ≠ nearestHalfInt s y.x0 ∨ w1 ≠ nearestHalfInt s y.x1 ∨
                 w2 ≠ nearestHalfInt s y.x2 ∨ w3 ≠ nearestHalfInt s y.x3 ∨
                 w4 ≠ nearestHalfInt s y.x4 ∨ w5 ≠ nearestHalfInt s y.x5 ∨
                 w6 ≠ nearestHalfInt s y.x6 ∨ w7 ≠ nearestHalfInt s y.x7 := by
        if h0 : w0 ≠ nearestHalfInt s y.x0 then exact Or.inl h0
        else if h1 : w1 ≠ nearestHalfInt s y.x1 then exact Or.inr (Or.inl h1)
        else if h2 : w2 ≠ nearestHalfInt s y.x2 then exact Or.inr (Or.inr (Or.inl h2))
        else if h3 : w3 ≠ nearestHalfInt s y.x3 then exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        else if h4 : w4 ≠ nearestHalfInt s y.x4 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        else if h5 : w5 ≠ nearestHalfInt s y.x5 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
        else if h6 : w6 ≠ nearestHalfInt s y.x6 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
        else if h7 : w7 ≠ nearestHalfInt s y.x7 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))
        else
          have e0 := Decidable.of_not_not h0; have e1 := Decidable.of_not_not h1
          have e2 := Decidable.of_not_not h2; have e3 := Decidable.of_not_not h3
          have e4 := Decidable.of_not_not h4; have e5 := Decidable.of_not_not h5
          have e6 := Decidable.of_not_not h6; have e7 := Decidable.of_not_not h7
          rw [e0, e1, e2, e3, e4, e5, e6, e7] at hweven
          exact False.elim (hodd hweven)
      have d0 := coord_alt_delta s y.x0 hs; have d1 := coord_alt_delta s y.x1 hs
      have d2 := coord_alt_delta s y.x2 hs; have d3 := coord_alt_delta s y.x3 hs
      have d4 := coord_alt_delta s y.x4 hs; have d5 := coord_alt_delta s y.x5 hs
      have d6 := coord_alt_delta s y.x6 hs; have d7 := coord_alt_delta s y.x7 hs
      have hslot : ∀ (yk yi wi : Int), wi ≠ nearestHalfInt s yi →
          residualAbs s yk ≥ residualAbs s yi →
          (yi - s * (2 * nearestHalfInt s yi)) * (yi - s * (2 * nearestHalfInt s yi)) +
          4 * s * (s - (residualAbs s yk : Int)) ≤
          (yi - s * (2 * wi)) * (yi - s * (2 * wi)) := by
        intro yk yi wi hne hge
        have hdl := flip_delta_le s yk yi hs hge
        have hdel := coord_alt_delta s yi hs
        have ha := coord_neq_ge_alt s yi wi hs hne
        have h1 : (yi - s * (2 * nearestHalfInt s yi)) * (yi - s * (2 * nearestHalfInt s yi)) +
            4 * s * (s - (residualAbs s yk : Int)) ≤
            (yi - s * (2 * nearestHalfInt s yi)) * (yi - s * (2 * nearestHalfInt s yi)) +
            4 * s * (s - (residualAbs s yi : Int)) := Int.add_le_add_left hdl _
        have hcancel : (yi - s * (2 * nearestHalfInt s yi)) * (yi - s * (2 * nearestHalfInt s yi)) +
            4 * s * (s - (residualAbs s yi : Int)) =
            (yi - s * (2 * altHalfInt s yi)) * (yi - s * (2 * altHalfInt s yi)) := by
          rw [← hdel, Int.add_comm, Int.sub_add_cancel]
        rw [hcancel] at h1
        exact Int.le_trans h1 ha
      have hminw : ∀ (yk : Int),
          (residualAbs s yk ≥ residualAbs s y.x0 ∧ residualAbs s yk ≥ residualAbs s y.x1 ∧
           residualAbs s yk ≥ residualAbs s y.x2 ∧ residualAbs s yk ≥ residualAbs s y.x3 ∧
           residualAbs s yk ≥ residualAbs s y.x4 ∧ residualAbs s yk ≥ residualAbs s y.x5 ∧
           residualAbs s yk ≥ residualAbs s y.x6 ∧ residualAbs s yk ≥ residualAbs s y.x7) →
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)) +
           (y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)) +
           (y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)) +
           (y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)) +
           (y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)) +
           (y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)) +
           (y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)) +
           (y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7))) +
          4 * s * (s - (residualAbs s yk : Int)) ≤
          ((y.x0 - s * (2 * w0)) * (y.x0 - s * (2 * w0)) +
           (y.x1 - s * (2 * w1)) * (y.x1 - s * (2 * w1)) +
           (y.x2 - s * (2 * w2)) * (y.x2 - s * (2 * w2)) +
           (y.x3 - s * (2 * w3)) * (y.x3 - s * (2 * w3)) +
           (y.x4 - s * (2 * w4)) * (y.x4 - s * (2 * w4)) +
           (y.x5 - s * (2 * w5)) * (y.x5 - s * (2 * w5)) +
           (y.x6 - s * (2 * w6)) * (y.x6 - s * (2 * w6)) +
           (y.x7 - s * (2 * w7)) * (y.x7 - s * (2 * w7))) := by
        intro yk ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩
        rcases hex with hne | hne | hne | hne | hne | hne | hne | hne
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨0, by decide⟩ (hslot yk y.x0 w0 hne g0)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨1, by decide⟩ (hslot yk y.x1 w1 hne g1)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨2, by decide⟩ (hslot yk y.x2 w2 hne g2)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨3, by decide⟩ (hslot yk y.x3 w3 hne g3)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨4, by decide⟩ (hslot yk y.x4 w4 hne g4)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨5, by decide⟩ (hslot yk y.x5 w5 hne g5)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨6, by decide⟩ (hslot yk y.x6 w6 hne g6)
        · exact sum8_replace_delta n0 n1 n2 n3 n4 n5 n6 n7 ⟨7, by decide⟩ (hslot yk y.x7 w7 hne g7)
      have ⟨hklt, hmax⟩ := flipIndex_spec s y
      have h0 := hmax 0 (by decide); have h1 := hmax 1 (by decide)
      have h2 := hmax 2 (by decide); have h3 := hmax 3 (by decide)
      have h4 := hmax 4 (by decide); have h5 := hmax 5 (by decide)
      have h6 := hmax 6 (by decide); have h7 := hmax 7 (by decide)
      generalize hk : flipIndex s y = k at h0 h1 h2 h3 h4 h5 h6 h7 hklt ⊢
      match k with
      | 0 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x0 - s * (2 * altHalfInt s y.x0)) * (y.x0 - s * (2 * altHalfInt s y.x0))) ⟨0, by decide⟩
        dsimp only [] at heq
        rw [heq, d0]; exact hminw y.x0 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 1 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x1 - s * (2 * altHalfInt s y.x1)) * (y.x1 - s * (2 * altHalfInt s y.x1))) ⟨1, by decide⟩
        dsimp only [] at heq
        rw [heq, d1]; exact hminw y.x1 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 2 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x2 - s * (2 * altHalfInt s y.x2)) * (y.x2 - s * (2 * altHalfInt s y.x2))) ⟨2, by decide⟩
        dsimp only [] at heq
        rw [heq, d2]; exact hminw y.x2 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 3 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x3 - s * (2 * altHalfInt s y.x3)) * (y.x3 - s * (2 * altHalfInt s y.x3))) ⟨3, by decide⟩
        dsimp only [] at heq
        rw [heq, d3]; exact hminw y.x3 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 4 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x4 - s * (2 * altHalfInt s y.x4)) * (y.x4 - s * (2 * altHalfInt s y.x4))) ⟨4, by decide⟩
        dsimp only [] at heq
        rw [heq, d4]; exact hminw y.x4 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 5 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x5 - s * (2 * altHalfInt s y.x5)) * (y.x5 - s * (2 * altHalfInt s y.x5))) ⟨5, by decide⟩
        dsimp only [] at heq
        rw [heq, d5]; exact hminw y.x5 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 6 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x6 - s * (2 * altHalfInt s y.x6)) * (y.x6 - s * (2 * altHalfInt s y.x6))) ⟨6, by decide⟩
        dsimp only [] at heq
        rw [heq, d6]; exact hminw y.x6 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | 7 =>
        simp only [resAt] at h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
        have heq := sum8_add_slot_eq
          ((y.x0 - s * (2 * nearestHalfInt s y.x0)) * (y.x0 - s * (2 * nearestHalfInt s y.x0)))
          ((y.x1 - s * (2 * nearestHalfInt s y.x1)) * (y.x1 - s * (2 * nearestHalfInt s y.x1)))
          ((y.x2 - s * (2 * nearestHalfInt s y.x2)) * (y.x2 - s * (2 * nearestHalfInt s y.x2)))
          ((y.x3 - s * (2 * nearestHalfInt s y.x3)) * (y.x3 - s * (2 * nearestHalfInt s y.x3)))
          ((y.x4 - s * (2 * nearestHalfInt s y.x4)) * (y.x4 - s * (2 * nearestHalfInt s y.x4)))
          ((y.x5 - s * (2 * nearestHalfInt s y.x5)) * (y.x5 - s * (2 * nearestHalfInt s y.x5)))
          ((y.x6 - s * (2 * nearestHalfInt s y.x6)) * (y.x6 - s * (2 * nearestHalfInt s y.x6)))
          ((y.x7 - s * (2 * nearestHalfInt s y.x7)) * (y.x7 - s * (2 * nearestHalfInt s y.x7)))
          ((y.x7 - s * (2 * altHalfInt s y.x7)) * (y.x7 - s * (2 * altHalfInt s y.x7))) ⟨7, by decide⟩
        dsimp only [] at heq
        rw [heq, d7]; exact hminw y.x7 ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      | m + 8 =>
        exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 8 m) hklt)

/-- Theorem 20: Global nearest-point optimality of `decode2E8Scaled` over ALL `c ∈ 2E_8`. -/
theorem decode2E8_optimal (s : Int) (hs : 0 < s) (y c : Vec8) (hc : is2E8 c) :
    Vec8.distSqScaled s y (decode2E8Scaled s y) ≤ Vec8.distSqScaled s y c := by
  unfold decode2E8Scaled
  dsimp only
  let c0 := decode2D8Scaled s y
  let yShift := Vec8.sub y (Vec8.scale s Vec8.ones)
  let c1 := Vec8.add (decode2D8Scaled s yShift) Vec8.ones
  have hpick0 : Vec8.distSqScaled s y (if Vec8.distSqScaled s y c0 ≤ Vec8.distSqScaled s y c1 then c0 else c1) ≤
      Vec8.distSqScaled s y c0 := by
    split
    · exact Int.le_refl _
    · rename_i h; exact Int.le_of_lt (Int.lt_of_not_ge h)
  have hpick1 : Vec8.distSqScaled s y (if Vec8.distSqScaled s y c0 ≤ Vec8.distSqScaled s y c1 then c0 else c1) ≤
      Vec8.distSqScaled s y c1 := by
    split
    · rename_i h; exact h
    · exact Int.le_refl _
  rcases int_emod2_cases c.x0 with h0 | h1
  · have hc2d : is2D8 c := ⟨h0, hc.1, hc.2⟩
    exact Int.le_trans hpick0 (decode2D8_optimal s hs y c hc2d)
  · have hones : is2E8 (Vec8.neg Vec8.ones) := by
      simp only [is2E8, sameParity8, Vec8.neg, Vec8.ones, Vec8.sum]
      exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, by decide⟩
    have hsub_eq : Vec8.sub c Vec8.ones = Vec8.add c (Vec8.neg Vec8.ones) := by
      cases c; simp only [Vec8.sub, Vec8.add, Vec8.neg, Vec8.ones, Int.sub_eq_add_neg]
    have hc2e8 := is2E8_add c (Vec8.neg Vec8.ones) hc hones
    rw [← hsub_eq] at hc2e8
    have hx0_even : (Vec8.sub c Vec8.ones).x0 % 2 = 0 := by
      simp only [Vec8.sub, Vec8.ones, Int.sub_eq_add_neg]
      rw [Int.add_emod, h1]; decide
    have hcshift : is2D8 (Vec8.sub c Vec8.ones) := ⟨hx0_even, hc2e8.1, hc2e8.2⟩
    have hopt := decode2D8_optimal s hs yShift (Vec8.sub c Vec8.ones) hcshift
    have hEq1 : Vec8.distSqScaled s y c1 = Vec8.distSqScaled s yShift (decode2D8Scaled s yShift) := by
      show Vec8.distSqScaled s y (Vec8.add (decode2D8Scaled s yShift) Vec8.ones) =
           Vec8.distSqScaled s yShift (decode2D8Scaled s yShift)
      cases y; cases decode2D8Scaled s yShift
      simp only [yShift, Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.add, Vec8.scale, Vec8.ones]
      have hl : ∀ a b : Int, a - s * (b + 1) = a - s * 1 - s * b := by
        intro a b
        rw [Int.mul_add, Int.mul_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, Int.add_comm (-(s * b)) (-s), Int.add_assoc]
      simp only [hl]
    have hEq2 : Vec8.distSqScaled s yShift (Vec8.sub c Vec8.ones) = Vec8.distSqScaled s y c := by
      cases y; cases c
      simp only [yShift, Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale, Vec8.ones]
      have hl : ∀ a b : Int, a - s * 1 - s * (b - 1) = a - s * b := by
        intro a b
        rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc a (-s),
            Int.add_left_comm (-s) (-(s * b)) s, Int.add_left_neg, Int.add_zero]
      simp only [hl]
    rw [← hEq1, hEq2] at hopt
    exact Int.le_trans hpick1 hopt

private theorem vec8_normSq_nonneg (u : Vec8) : 0 ≤ Vec8.normSq u := by
  cases u with
  | mk u0 u1 u2 u3 u4 u5 u6 u7 =>
    simp only [Vec8.normSq, Vec8.dot]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
        (RatQ.int_sq_nonneg u0) (RatQ.int_sq_nonneg u1))
        (RatQ.int_sq_nonneg u2)) (RatQ.int_sq_nonneg u3))
      (RatQ.int_sq_nonneg u4)) (RatQ.int_sq_nonneg u5))
      (RatQ.int_sq_nonneg u6)) (RatQ.int_sq_nonneg u7)

private theorem sum_nonneg_eq_zero_left {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have := Int.add_le_add_left hb a
    rw [Int.add_zero, h] at this; exact this
  have ha_eq : a = 0 := Int.le_antisymm ha0 ha
  rw [ha_eq, Int.zero_add] at h
  exact ⟨ha_eq, h⟩

private theorem sq_eq_zero_iff (a : Int) (ha : a * a = 0) : a = 0 := by
  cases Int.mul_eq_zero.mp ha with
  | inl h => exact h
  | inr h => exact h

private theorem vec8_eq_of_normSq_zero {u : Vec8} (h : Vec8.normSq u = 0) : u = Vec8.zero := by
  cases u with
  | mk u0 u1 u2 u3 u4 u5 u6 u7 =>
    simp only [Vec8.normSq, Vec8.dot] at h
    have s0 := RatQ.int_sq_nonneg u0; have s1 := RatQ.int_sq_nonneg u1
    have s2 := RatQ.int_sq_nonneg u2; have s3 := RatQ.int_sq_nonneg u3
    have s4 := RatQ.int_sq_nonneg u4; have s5 := RatQ.int_sq_nonneg u5
    have s6 := RatQ.int_sq_nonneg u6; have s7 := RatQ.int_sq_nonneg u7
    have ⟨p6, e7⟩ := sum_nonneg_eq_zero_left
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg s0 s1) s2) s3) s4) s5) s6) s7 h
    have ⟨p5, e6⟩ := sum_nonneg_eq_zero_left
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg s0 s1) s2) s3) s4) s5) s6 p6
    have ⟨p4, e5⟩ := sum_nonneg_eq_zero_left
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg s0 s1) s2) s3) s4) s5 p5
    have ⟨p3, e4⟩ := sum_nonneg_eq_zero_left
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg s0 s1) s2) s3) s4 p4
    have ⟨p2, e3⟩ := sum_nonneg_eq_zero_left
      (Int.add_nonneg (Int.add_nonneg s0 s1) s2) s3 p3
    have ⟨p1, e2⟩ := sum_nonneg_eq_zero_left (Int.add_nonneg s0 s1) s2 p2
    have ⟨e0, e1⟩ := sum_nonneg_eq_zero_left s0 s1 p1
    simp only [Vec8.zero, Vec8.mk.injEq]
    exact ⟨sq_eq_zero_iff _ e0, sq_eq_zero_iff _ e1, sq_eq_zero_iff _ e2, sq_eq_zero_iff _ e3,
           sq_eq_zero_iff _ e4, sq_eq_zero_iff _ e5, sq_eq_zero_iff _ e6, sq_eq_zero_iff _ e7⟩

/-- Theorem 21: Exact fixed-point property on `2E_8`: decoding `s * x` returns `x`. -/
theorem decode2E8_fixed_point (s : Int) (hs : 0 < s) (x : Vec8) (hx : is2E8 x) :
    decode2E8Scaled s (Vec8.scale s x) = x := by
  have hopt := decode2E8_optimal s hs (Vec8.scale s x) x hx
  have hzero : Vec8.distSqScaled s (Vec8.scale s x) x = 0 := by
    cases x; simp [Vec8.distSqScaled, Vec8.normSq, Vec8.dot, Vec8.sub, Vec8.scale]
  rw [hzero] at hopt
  have hnonneg : 0 ≤ Vec8.distSqScaled s (Vec8.scale s x) (decode2E8Scaled s (Vec8.scale s x)) :=
    vec8_normSq_nonneg _
  unfold Vec8.distSqScaled at hopt hnonneg
  have hdz := vec8_eq_of_normSq_zero (Int.le_antisymm hopt hnonneg)
  have hcancel : ∀ a b : Int, s * a - s * b = 0 → b = a := by
    intro a b hab
    have h1 : s * (a - b) = 0 := by rw [Int.mul_sub]; exact hab
    have h2 : a - b = 0 := by
      cases Int.mul_eq_zero.mp h1 with
      | inl hsz => exact False.elim (Int.ne_of_gt hs hsz)
      | inr h => exact h
    have h3 := Int.sub_add_cancel a b
    rw [h2, Int.zero_add] at h3
    exact h3
  cases hxe : x with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    cases hde : decode2E8Scaled s (Vec8.scale s ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩) with
    | mk d0 d1 d2 d3 d4 d5 d6 d7 =>
      rw [hxe, hde] at hdz
      simp only [Vec8.sub, Vec8.scale, Vec8.zero, Vec8.mk.injEq] at hdz
      simp only [Vec8.mk.injEq]
      exact ⟨hcancel x0 d0 hdz.1, hcancel x1 d1 hdz.2.1, hcancel x2 d2 hdz.2.2.1,
             hcancel x3 d3 hdz.2.2.2.1, hcancel x4 d4 hdz.2.2.2.2.1, hcancel x5 d5 hdz.2.2.2.2.2.1,
             hcancel x6 d6 hdz.2.2.2.2.2.2.1, hcancel x7 d7 hdz.2.2.2.2.2.2.2⟩

/-- Theorem 22: Conway-Sloane decoder idempotence `Q(s * Q(y)) = Q(y)`. -/
theorem decode2E8_idempotent (s : Int) (hs : 0 < s) (y : Vec8) :
    decode2E8Scaled s (Vec8.scale s (decode2E8Scaled s y)) = decode2E8Scaled s y :=
  decode2E8_fixed_point s hs (decode2E8Scaled s y) (decode2E8_mem s y)

/-! ### NestQuant Definition 4.1 Voronoi Modulo Codebook `C = Λ ∩ q V_Λ ≅ Z_q^8` -/

def voronoiEncode (q : Int) (v : Vec8) : Vec8 :=
  ⟨v.x0 % q, v.x1 % q, v.x2 % q, v.x3 % q,
   v.x4 % q, v.x5 % q, v.x6 % q, v.x7 % q⟩

def voronoiQuot (q : Int) (v : Vec8) : Vec8 :=
  ⟨v.x0 / q, v.x1 / q, v.x2 / q, v.x3 / q,
   v.x4 / q, v.x5 / q, v.x6 / q, v.x7 / q⟩

def inCube (q : Int) (c : Vec8) : Prop :=
  (0 ≤ c.x0 ∧ c.x0 < q) ∧ (0 ≤ c.x1 ∧ c.x1 < q) ∧
  (0 ≤ c.x2 ∧ c.x2 < q) ∧ (0 ≤ c.x3 ∧ c.x3 < q) ∧
  (0 ≤ c.x4 ∧ c.x4 < q) ∧ (0 ≤ c.x5 ∧ c.x5 < q) ∧
  (0 ≤ c.x6 ∧ c.x6 < q) ∧ (0 ≤ c.x7 ∧ c.x7 < q)

def voronoiDecode (q : Int) (c : Vec8) : Vec8 :=
  let xc := mulG c
  let u := decode2E8Scaled q xc
  Vec8.sub xc (Vec8.scale q u)

def voronoiOverload (q : Int) (v : Vec8) : Bool :=
  voronoiDecode q (voronoiEncode q v) != mulG v

def strictVoronoiInterior (q : Int) (x : Vec8) : Prop :=
  ∀ w : Vec8, is2E8 w → w ≠ Vec8.zero → Vec8.normSq x < Vec8.distSqScaled q x w

private theorem mulG_add (a b : Vec8) : mulG (Vec8.add a b) = Vec8.add (mulG a) (mulG b) := by
  cases a; cases b
  simp only [mulG, Vec8.add, Vec8.mk.injEq, Int.mul_add]
  have h2 : ∀ (p q r s : Int), p + q + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [Int.add_assoc p q (r + s), Int.add_left_comm q r s, ← Int.add_assoc p r (q + s)]
  refine ⟨trivial, h2 _ _ _ _, h2 _ _ _ _, h2 _ _ _ _, ?_, h2 _ _ _ _, h2 _ _ _ _, h2 _ _ _ _⟩
  exact (add8_add8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

private theorem mulG_scale (q : Int) (a : Vec8) : mulG (Vec8.scale q a) = Vec8.scale q (mulG a) := by
  cases a
  simp only [mulG, Vec8.scale, Int.mul_add]
  have hcomm : ∀ c x : Int, c * (q * x) = q * (c * x) := fun c x => Int.mul_left_comm c q x
  simp only [hcomm]

private theorem mulG_linear_decomp (q : Int) (v : Vec8) :
    mulG v = Vec8.add (Vec8.scale q (mulG (voronoiQuot q v))) (mulG (voronoiEncode q v)) := by
  rw [← mulG_scale, ← mulG_add]
  apply congrArg mulG
  cases v
  simp only [Vec8.add, Vec8.scale, voronoiQuot, voronoiEncode, Int.mul_ediv_add_emod]

/-- Theorem 23: Modulo-`q` codeword always lies in `[0, q)^8` (`Z_q^8`). -/
theorem voronoiEncode_bounds (q : Int) (hq : 2 ≤ q) (v : Vec8) : inCube q (voronoiEncode q v) := by
  have hpos : 0 < q := Int.lt_of_lt_of_le (by decide : (0 : Int) < 2) hq
  have hne : q ≠ 0 := Int.ne_of_gt hpos
  simp only [inCube, voronoiEncode]
  exact ⟨⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩,
         ⟨Int.emod_nonneg _ hne, Int.emod_lt_of_pos _ hpos⟩⟩

/-- Theorem 24: Definition 4.1 Voronoi coset soundness: `x - voronoiDecode(x mod q) ∈ q * 2E_8`. -/
theorem voronoiDecode_coset_sound (q : Int) (v : Vec8) :
    ∃ u : Vec8, is2E8 u ∧
      Vec8.sub (mulG v) (voronoiDecode q (voronoiEncode q v)) = Vec8.scale q u := by
  let k := mulG (voronoiQuot q v)
  let u0 := decode2E8Scaled q (mulG (voronoiEncode q v))
  refine ⟨Vec8.add k u0, is2E8_add k u0 (mulG_is2E8 _) (decode2E8_mem q _), ?_⟩
  have hlin := mulG_linear_decomp q v
  unfold voronoiDecode
  dsimp only
  rw [hlin]
  change Vec8.sub (Vec8.add (Vec8.scale q k) (mulG (voronoiEncode q v)))
                  (Vec8.sub (mulG (voronoiEncode q v)) (Vec8.scale q u0)) =
         Vec8.scale q (Vec8.add k u0)
  cases k; cases u0; cases mulG (voronoiEncode q v)
  simp only [Vec8.add, Vec8.sub, Vec8.scale, Vec8.mk.injEq]
  have hd : ∀ a b c : Int, q * a + c - (c - q * b) = q * (a + b) := by
    intro a b c
    rw [Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
        Int.add_assoc (q * a) c, ← Int.add_assoc c (-c), Int.add_right_neg, Int.zero_add]
  exact ⟨hd _ _ _, hd _ _ _, hd _ _ _, hd _ _ _, hd _ _ _, hd _ _ _, hd _ _ _, hd _ _ _⟩

/-- Theorem 25: Voronoi decoder returns a minimum-norm coset representative in `G c + q * 2E_8`. -/
theorem voronoiDecode_min_norm (q : Int) (hq : 2 ≤ q) (c u : Vec8) (hu : is2E8 u) :
    Vec8.normSq (voronoiDecode q c) ≤ Vec8.normSq (Vec8.sub (mulG c) (Vec8.scale q u)) := by
  unfold voronoiDecode
  exact decode2E8_optimal q (Int.lt_of_lt_of_le (by decide : (0 : Int) < 2) hq) (mulG c) u hu

/-- Theorem 26: Exact recovery inside the strict Voronoi interior `q * int(V_{2E_8})`. -/
theorem voronoi_interior_exact_recovery (q : Int) (hq : 2 ≤ q) (v : Vec8)
    (hint : strictVoronoiInterior q (mulG v)) :
    voronoiDecode q (voronoiEncode q v) = mulG v ∧ voronoiOverload q v = false := by
  have hcoset := voronoiDecode_coset_sound q v
  rcases hcoset with ⟨w, hw, hsub⟩
  have hdec_eq : voronoiDecode q (voronoiEncode q v) = Vec8.sub (mulG v) (Vec8.scale q w) := by
    have hsw : ∀ a b c : Int, a - b = c → b = a - c := by
      intro a b c h
      rw [← h, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
          ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    cases hmv : mulG v; cases hvd : voronoiDecode q (voronoiEncode q v); cases hw' : Vec8.scale q w
    rw [hmv, hvd, hw'] at hsub
    simp only [Vec8.sub, Vec8.mk.injEq] at hsub ⊢
    exact ⟨hsw _ _ _ hsub.1, hsw _ _ _ hsub.2.1, hsw _ _ _ hsub.2.2.1,
           hsw _ _ _ hsub.2.2.2.1, hsw _ _ _ hsub.2.2.2.2.1, hsw _ _ _ hsub.2.2.2.2.2.1,
           hsw _ _ _ hsub.2.2.2.2.2.2.1, hsw _ _ _ hsub.2.2.2.2.2.2.2⟩
  have hmin := voronoiDecode_min_norm q hq (voronoiEncode q v)
      (Vec8.neg (mulG (voronoiQuot q v))) (is2E8_neg _ (mulG_is2E8 _))
  have hlin := mulG_linear_decomp q v
  have hzero_coset :
      Vec8.sub (mulG (voronoiEncode q v)) (Vec8.scale q (Vec8.neg (mulG (voronoiQuot q v)))) = mulG v := by
    rw [hlin]
    cases mulG (voronoiQuot q v); cases mulG (voronoiEncode q v)
    simp only [Vec8.sub, Vec8.add, Vec8.scale, Vec8.neg, Vec8.mk.injEq]
    have hf : ∀ a b : Int, b - q * -a = q * a + b := by
      intro a b; rw [Int.mul_neg, Int.sub_neg, Int.add_comm]
    exact ⟨hf _ _, hf _ _, hf _ _, hf _ _, hf _ _, hf _ _, hf _ _, hf _ _⟩
  rw [hzero_coset] at hmin
  have hw0 : w = Vec8.zero := by
    if h : w = Vec8.zero then
      exact h
    else
      have hlt := hint w hw h
      rw [hdec_eq] at hmin
      exact False.elim (Int.not_lt.mpr hmin hlt)
  have hrec : voronoiDecode q (voronoiEncode q v) = mulG v := by
    rw [hdec_eq, hw0]
    cases mulG v
    simp [Vec8.sub, Vec8.scale, Vec8.zero]
  refine ⟨hrec, ?_⟩
  unfold voronoiOverload
  rw [hrec]
  simp

end PolarNestQuant.E8Voronoi
