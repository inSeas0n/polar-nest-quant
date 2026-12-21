/-
  EmitGoldenVectors.lean — Differential Refinement Golden Vector Emitter
  (Pure-Init Lean 4.37.0, 31 executable vectors across all 4 kernel modules).

  Run strictly from the `lean/` directory via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean

  Emits deterministic LF JSON (`../artifacts/golden_vectors.json`) for bit-exact
  parity across Lean 4, Python/NumPy, C++20 AVX-512, and RTX sm_89 CUDA NVRTC.
-/
import PolarNestQuant

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace EmitGoldenVectors

open ConstellationCore
open PolarNestQuant.E8Voronoi
open PolarNestQuant.QALDLQ
open PolarNestQuant.PolarConstrD
open PolarNestQuant.QuantGoodness

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonIntList (xs : List Int) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def rowE8Basis (name : String) (v : Vec8) : String :=
  let x := mulG v
  let rec4 := mulGInv4 x
  let mem := is2E8Bool x
  let nsq := Vec8.normSq x
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"e8_basis_inverse\",\n" ++
  "      \"v\": " ++ jsonIntList (Vec8.toList v) ++ ",\n" ++
  "      \"x\": " ++ jsonIntList (Vec8.toList x) ++ ",\n" ++
  "      \"rec4\": " ++ jsonIntList (Vec8.toList rec4) ++ ",\n" ++
  "      \"is_2e8\": " ++ jsonBool mem ++ ",\n" ++
  "      \"norm_sq\": " ++ toString nsq ++ "\n" ++
  "    }"

private def rowE8Reject (name : String) (x : Vec8) : String :=
  let mem := is2E8Bool x
  let nsq := Vec8.normSq x
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"e8_membership_check\",\n" ++
  "      \"x\": " ++ jsonIntList (Vec8.toList x) ++ ",\n" ++
  "      \"is_2e8\": " ++ jsonBool mem ++ ",\n" ++
  "      \"norm_sq\": " ++ toString nsq ++ "\n" ++
  "    }"

private def rowConwaySloane (name : String) (scale : Int) (y : Vec8) : String :=
  let decoded := decode2E8Scaled scale y
  let dist := Vec8.distSqScaled scale y decoded
  let mem := is2E8Bool decoded
  let idem := decode2E8Scaled scale (Vec8.scale scale decoded) == decoded
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"conway_sloane_decode\",\n" ++
  "      \"scale\": " ++ toString scale ++ ",\n" ++
  "      \"y\": " ++ jsonIntList (Vec8.toList y) ++ ",\n" ++
  "      \"decoded\": " ++ jsonIntList (Vec8.toList decoded) ++ ",\n" ++
  "      \"dist_sq_scaled\": " ++ toString dist ++ ",\n" ++
  "      \"is_2e8\": " ++ jsonBool mem ++ ",\n" ++
  "      \"idempotent\": " ++ jsonBool idem ++ "\n" ++
  "    }"

private def rowVoronoiMod (name : String) (q : Int) (v : Vec8) : String :=
  let x := mulG v
  let code := voronoiEncode q v
  let xhat := voronoiDecode q code
  let ov := voronoiOverload q v
  let nsq := Vec8.normSq xhat
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"voronoi_modulo\",\n" ++
  "      \"q\": " ++ toString q ++ ",\n" ++
  "      \"v\": " ++ jsonIntList (Vec8.toList v) ++ ",\n" ++
  "      \"x\": " ++ jsonIntList (Vec8.toList x) ++ ",\n" ++
  "      \"code\": " ++ jsonIntList (Vec8.toList code) ++ ",\n" ++
  "      \"decoded\": " ++ jsonIntList (Vec8.toList xhat) ++ ",\n" ++
  "      \"overload\": " ++ jsonBool ov ++ ",\n" ++
  "      \"norm_sq\": " ++ toString nsq ++ "\n" ++
  "    }"

private def rowQALDLQ (name : String) (h j w u : Int) : String :=
  let lossU := qaLossScaled h j w u
  let schur := schurFloorScaled h j w
  let naive := naiveLossScaled h j w
  let pen := naive - schur
  let beatsNaive := decide (schur < naive)
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"qa_ldlq_schur\",\n" ++
  "      \"h\": " ++ toString h ++ ",\n" ++
  "      \"j\": " ++ toString j ++ ",\n" ++
  "      \"w\": " ++ toString w ++ ",\n" ++
  "      \"u\": " ++ toString u ++ ",\n" ++
  "      \"qa_loss_scaled\": " ++ toString lossU ++ ",\n" ++
  "      \"schur_floor_scaled\": " ++ toString schur ++ ",\n" ++
  "      \"naive_loss_scaled\": " ++ toString naive ++ ",\n" ++
  "      \"bias_penalty_scaled\": " ++ toString pen ++ ",\n" ++
  "      \"qa_beats_naive\": " ++ jsonBool beatsNaive ++ "\n" ++
  "    }"

private def rowBetaUnion (name : String) (b1 b2 r rCov ovPen : Int) : String :=
  let c1 := betaScaleCost b1 r rCov ovPen
  let c2 := betaScaleCost b2 r rCov ovPen
  let cBest := betaUnionTwoCost b1 b2 r rCov ovPen
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"beta_union_cost\",\n" ++
  "      \"b1\": " ++ toString b1 ++ ",\n" ++
  "      \"b2\": " ++ toString b2 ++ ",\n" ++
  "      \"r\": " ++ toString r ++ ",\n" ++
  "      \"r_cov\": " ++ toString rCov ++ ",\n" ++
  "      \"ov_pen\": " ++ toString ovPen ++ ",\n" ++
  "      \"c1\": " ++ toString c1 ++ ",\n" ++
  "      \"c2\": " ++ toString c2 ++ ",\n" ++
  "      \"best_cost\": " ++ toString cBest ++ "\n" ++
  "    }"

private def sampleSegCost (i j : Nat) : Int :=
  if j ≤ i then 0 else
    let d : Int := (j - i : Nat)
    d * d + 2 * d

private def rowBetaDP (name : String) (k n : Nat) : String :=
  let cost := betaDP sampleSegCost k n
  let mono := decide (betaDP sampleSegCost (k + 1) n ≤ cost)
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"beta_bellman_dp\",\n" ++
  "      \"k\": " ++ toString k ++ ",\n" ++
  "      \"n\": " ++ toString n ++ ",\n" ++
  "      \"dp_cost\": " ++ toString cost ++ ",\n" ++
  "      \"monotone_next\": " ++ jsonBool mono ++ "\n" ++
  "    }"

private def rowPolarConstrD (name : String) (x y : Int) (n k0 k1 : Nat) : String :=
  let s := x + y
  let b0 := bit0 s
  let b1 := bit1 s
  let carry := andBit (bit0 x) (bit0 y)
  let ldet := log2DetConstrD n k0 k1
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"polar_constr_d\",\n" ++
  "      \"x\": " ++ toString x ++ ",\n" ++
  "      \"y\": " ++ toString y ++ ",\n" ++
  "      \"sum_bit0\": " ++ toString b0 ++ ",\n" ++
  "      \"sum_bit1\": " ++ toString b1 ++ ",\n" ++
  "      \"carry\": " ++ toString carry ++ ",\n" ++
  "      \"n_dim\": " ++ toString n ++ ",\n" ++
  "      \"k0\": " ++ toString k0 ++ ",\n" ++
  "      \"k1\": " ++ toString k1 ++ ",\n" ++
  "      \"log2_det\": " ++ toString ldet ++ "\n" ++
  "    }"

private def rowArikan (name : String) (zn : Int) (zd : Nat) (hzd : 0 < zd) : String :=
  let z : RatQ := ⟨zn, zd, hzd⟩
  let zp := zPlus z
  let zm := zMinusBound z
  let dec := RatQ.bltRat zp z
  let lt1 := RatQ.bltRat zm RatQ.one
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"arikan_bhattacharyya\",\n" ++
  "      \"z_num\": " ++ toString zn ++ ",\n" ++
  "      \"z_den\": " ++ toString zd ++ ",\n" ++
  "      \"z_plus_num\": " ++ toString zp.num ++ ",\n" ++
  "      \"z_plus_den\": " ++ toString zp.den ++ ",\n" ++
  "      \"z_minus_num\": " ++ toString zm.num ++ ",\n" ++
  "      \"z_minus_den\": " ++ toString zm.den ++ ",\n" ++
  "      \"plus_strict_decay\": " ++ jsonBool dec ++ ",\n" ++
  "      \"minus_lt_one\": " ++ jsonBool lt1 ++ "\n" ++
  "    }"

private def rowNSM (name : String) (gn : Int) (gd : Nat) (hgd : 0 < gd) : String :=
  let gp : RatQ := ⟨gn, gd, hgd⟩
  let hierOk := checkNSMHierarchy
  let beatsE8 := checkPolarBeatsE8 gp
  let beatsZ := RatQ.bltRat gp gZ
  "    {\n" ++
  "      \"name\": " ++ jsonStr name ++ ",\n" ++
  "      \"kind\": \"nsm_certificate\",\n" ++
  "      \"g_num\": " ++ toString gn ++ ",\n" ++
  "      \"g_den\": " ++ toString gd ++ ",\n" ++
  "      \"hierarchy_ok\": " ++ jsonBool hierOk ++ ",\n" ++
  "      \"beats_e8\": " ++ jsonBool beatsE8 ++ ",\n" ++
  "      \"beats_z\": " ++ jsonBool beatsZ ++ "\n" ++
  "    }"

private def allRows : List String := [
  -- 1. 2E_8 Appendix E basis, 4*G^-1 inverse, membership (4 vectors)
  rowE8Basis "e8_basis_odd_coset" ⟨1, 0, -1, 1, 0, -1, 1, 0⟩,
  rowE8Basis "e8_basis_even_coset" ⟨2, -1, 1, 0, -2, 1, 0, 1⟩,
  rowE8Basis "e8_basis_negative_mix" ⟨-1, 2, -1, -2, 1, 0, -1, 2⟩,
  rowE8Reject "e8_reject_mixed_parity" ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
  rowE8Reject "e8_reject_bad_sum_mod4" ⟨2, 0, 0, 0, 0, 0, 0, 0⟩,

  -- 2. Conway-Sloane two-coset parity-flip decoder (6 vectors)
  rowConwaySloane "cs_even_no_flip_s2" 2 ⟨4, 0, -4, 0, 4, 0, -4, 0⟩,
  rowConwaySloane "cs_even_parity_flip_s4" 4 ⟨7, 1, 0, 0, 0, 0, 0, 0⟩,
  rowConwaySloane "cs_odd_no_flip_s4" 4 ⟨5, 5, 3, 5, -3, -5, -3, -3⟩,
  rowConwaySloane "cs_odd_parity_flip_s8" 8 ⟨9, 9, 9, 9, 9, 9, 9, -2⟩,
  rowConwaySloane "cs_tie_break_lowest_idx_s2" 2 ⟨2, 2, 2, 0, 0, 0, 0, 0⟩,
  rowConwaySloane "cs_large_scale_s16" 16 ⟨33, -15, 19, -29, 51, -13, 17, -45⟩,

  -- 3. NestQuant Def 4.1 Voronoi modulo q in {2, 3, 4, 8, 16} (6 vectors)
  rowVoronoiMod "voronoi_q2_interior" 2 ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
  rowVoronoiMod "voronoi_q3_interior" 3 ⟨1, 0, -1, 0, 1, 0, 0, 0⟩,
  rowVoronoiMod "voronoi_q4_interior" 4 ⟨1, 0, 1, -1, 0, 1, -1, 0⟩,
  rowVoronoiMod "voronoi_q4_overload" 4 ⟨3, 2, 3, -2, 3, -3, 2, 1⟩,
  rowVoronoiMod "voronoi_q8_interior" 8 ⟨2, -1, 1, 0, -1, 1, 0, -1⟩,
  rowVoronoiMod "voronoi_q16_overload" 16 ⟨15, -7, 11, -9, 13, -11, 9, -13⟩,

  -- 4. NestQuant Lemma 4.2 QA-LDLQ exact shrinkage & Schur floor (3 vectors)
  rowQALDLQ "qaldlq_moderate_weight" 10 3 7 5,
  rowQALDLQ "qaldlq_heavy_tail_outlier" 12 4 25 18,
  rowQALDLQ "qaldlq_zero_weight_tie" 8 5 0 0,

  -- 5. NestQuant Appendix F multi-scale beta-union & Bellman DP (4 vectors)
  rowBetaUnion "beta_granular_inner_win" 2 5 6 4 100,
  rowBetaUnion "beta_overload_outer_cap" 2 5 12 4 100,
  rowBetaDP "beta_dp_k1_n6" 1 6,
  rowBetaDP "beta_dp_k2_n8" 2 8,

  -- 6. Polar Construction-D carry closure & log2-determinant (3 vectors)
  rowPolarConstrD "polar_d_carry_n8" 3 7 8 1 4,
  rowPolarConstrD "polar_d_carry_n64" 5 11 64 12 40,
  rowPolarConstrD "polar_d_nocarry_n256" 6 10 256 48 168,

  -- 7. Arikan polarization & Bhattacharyya recursion (2 vectors)
  rowArikan "arikan_z_half" 1 2 (by decide),
  rowArikan "arikan_z_three_quarters" 3 4 (by decide),

  -- 8. Exact NSM hierarchy & Theorem 4 dominance (2 vectors)
  rowNSM "nsm_polar_beats_e8" 7026 100000 (by decide),
  rowNSM "nsm_d4_upper_loses_e8" 76604 1000000 (by decide)
]

def emitJson : String :=
  "{\n" ++
  "  \"schema_version\": \"polar-nest-quant-golden-v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString allRows.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" allRows ++ "\n" ++
  "  ]\n" ++
  "}\n"

end EmitGoldenVectors

def main : IO Unit := do
  let outPath : System.FilePath := "../artifacts/golden_vectors.json"
  IO.FS.writeFile outPath EmitGoldenVectors.emitJson
  IO.println s!"Emitted {EmitGoldenVectors.allRows.length} golden vectors to {outPath}"
