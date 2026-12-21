<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg" />
    <img alt="PolarNestQuant v1.0.0 — Pure-Init Lean 4.37.0 and Dual-Rail Silicon Engine" src="assets/hero-light.svg" width="900" />
  </picture>
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25500836"><img alt="DOI 10.5281/zenodo.25500836" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25500836-3085FF?style=flat-square" /></a>
  <a href="formalization.yaml"><img alt="Lean 4.37.0" src="https://img.shields.io/badge/Lean-4.37.0_Pure--Init-1A73E8?style=flat-square" /></a>
  <a href="comparator.json"><img alt="Palomar 5/5" src="https://img.shields.io/badge/Palomar-5%2F5_KERNEL__PARANOID-00C86B?style=flat-square" /></a>
  <a href="artifacts/silicon_parity_receipt.json"><img alt="Cross-ISA Parity" src="https://img.shields.io/badge/Golden_Parity-31%2F31_Bit--Exact-7C3AED?style=flat-square" /></a>
  <a href="LICENSE"><img alt="License MIT" src="https://img.shields.io/badge/License-MIT-475569?style=flat-square" /></a>
</p>

# PolarNestQuant v1.0.0

**Pure-Init Lean 4.37.0 formalization and dual-rail silicon engine unifying Polar Lattice Quantization Goodness (`arXiv:2405.04051`) and NestQuant `2E_8` Voronoi Modulo Codes, Lemma 4.2 QA-LDLQ, and Appendix F Multi-Scale Beta-DP (`arXiv:2502.09720`).**

Every owned theorem compiles under `leanprover/lean4:v4.37.0` with zero Mathlib4, zero `Classical.choice`, zero `sorry`, and axioms strictly `<= {propext, Quot.sound}` (`84` owned theorems, `10/10` failing negative refutations, `5/5` Palomar `KERNEL_PARANOID` in `2.93 s`). All `31` Lean-emitted golden vectors and fused `2E_8` Voronoi dequantize-GEMV execute bit-exact (`0` mismatches, `0` ULP) across Lean 4, Python/NumPy, `C++20 AVX-512`, and bounded `RTX sm_89` CUDA NVRTC.

## Headline Verified Metrics

| Verification & Performance Axis | Certified / Measured Result | Artifact / Source |
| :--- | :--- | :--- |
| **Pure-Init Lean 4.37.0 Tower** | `84` owned theorems (`0` Choice, `<= {propext, Quot.sound}`), `10/10` failing `lean/neg/` | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **Palomar `KERNEL_PARANOID`** | `5/5` independent kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker`, `nanoda`) in `2.93 s` | [comparator.json](comparator.json) |
| **Vendored `ConstellationCore`** | `2,466` LOC verbatim (`SHA-256 b0d56d27...`), vendor-excluded Dual-TCB `<= 5.0%` | [constellation_core_pin.json](artifacts/constellation_core_pin.json) |
| **4-Backend Golden-Vector Parity** | `31/31` vectors, `0` mismatches across Lean 4, Python/NumPy, `C++20 AVX-512`, `CUDA sm_89` | [silicon_parity_receipt.json](artifacts/silicon_parity_receipt.json) |
| **Fused `2E_8` Dequant-GEMV (`4096x1024`, `q=8`)** | `6.60x` AVX-512 SoA (`1.05 Gwt/s`), `155.7x` RTX `sm_89` (`24.82 Gwt/s`, `0 B` spill), `0`-ULP exact | [e8_voronoi_avx512.cpp](native/e8_voronoi_avx512.cpp) |
| **Empirical `2E_8` Voronoi NSM (`n=5` seeds)** | `0.071736` (`0.075%` vs exact `929/12960 = 0.071682`; strictly `< G(Z) = 1/12 = 0.083333`) | [benchmark_receipt.json](artifacts/benchmark_receipt.json) |
| **Polar Construction-D NSM (`N=8..256`)** | `0.07240` (`N=8`) down to `0.06374` (`N=128`) and `0.06430` (`N=256`); all `6/6` strictly `< 1/12` | [polar_constr_d.py](src/polarnestquant/polar_constr_d.py) |
| **LLM Matrix-Product QA-LDLQ (`2..4` bpw)** | Wins `15/15` trials vs Naive-LDLQ (`-50.5%` at 2 bpw, `-20.2%` at 3 bpw, `-4.9%` at 4 bpw) & RTN (`-38%` to `-64%`); Pearson `0.998`, Spearman `0.999`, `0` U-curve | [run_benchmarks.py](scripts/run_benchmarks.py) |

## Lean 4.37.0 4-Module Tower

| Module | Theorems | Core Certified Results |
| :--- | :---: | :--- |
| [E8Voronoi.lean](lean/PolarNestQuant/E8Voronoi.lean) | `26` | NestQuant Appendix E basis `G`, `det(G) = +256`, `G * (4*G^-1) = 4*I_8`, even Gram diag `[8,16,8,8,8,8,8,8]`, Conway-Sloane global optimality & idempotence, Def 4.1 Voronoi modulo coset soundness |
| [QALDLQ.lean](lean/PolarNestQuant/QALDLQ.lean) | `20` | Cleared-denominator Lemma 4.2 completion-of-square, nonnegative Schur floor, strict dominance of `w_tilde = w*h/(h+j)` over naive LDLQ (`J=0`), Appendix F multi-scale beta-union & Bellman DP optimality |
| [PolarConstrD.lean](lean/PolarNestQuant/PolarConstrD.lean) | `20` | `arXiv:2405.04051` binary partition chain, Construction-D carry closure (`a & b in C_1`), exact `log2Det = 2N - (k0 + k1)`, exact `RatQ` Arikan conservation (`I^- + I^+ = 2I`) and Bhattacharyya bounds |
| [QuantGoodness.lean](lean/PolarNestQuant/QuantGoodness.lean) | `18` | Exact rational NSM ordering `5855/100000 < 929/12960 < 76603/1000000 < G(D_4) < 76604/1000000 < 1/12` via `28800*G(D_4)^2 = 169`, `>= 13%` `E_8` gain over `Z`, Theorem 4 finite-blocklength dominance |

## Quickstart

```python
from polarnestquant import decode_2e8_scaled, mul_g, voronoi_decode, voronoi_encode

v = [1, 0, -1, 1, 0, -1, 1, 0]
x = mul_g(v)                       # [1, -1, 1, 3, 1, 3, -1, 1] in 2E_8
code = voronoi_encode(4, v)        # [1, 0, 3, 1, 0, 3, 1, 0] in Z_4^8
assert voronoi_decode(4, code) == x
assert decode_2e8_scaled(1, x) == x
```

```bash
# 1. Verify Lean 4.37.0 tower, axioms, golden vectors, and 10 negative refutations
cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean

# 2. Verify Python/NumPy, Z3 5.5.0 laws, Dual-TCB, and Zero-PII hygiene
pip install -e ".[dev]"
ruff check . && pytest -q
python -m polarnestquant.cli verify-golden --golden artifacts/golden_vectors.json
```

<!-- fleet:constellation:start -->
Part of the [inSeas0n](https://github.com/inSeas0n) Formal Verification Constellation — Pillar I (`geometry/coverings-quantizers`) with cross-pillar bridge to Pillar II (`silicon/llm-runtime-inference`). See [jordanendres.com](https://jordanendres.com) and [llms.txt](llms.txt).
<!-- fleet:constellation:end -->

## Citation & Affiliation Disclaimer

Authored by **Jordan D. Endres** (Independent Researcher, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)) with AI assistance from Antigravity (`Gemini 4 Neon xHigh`). See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE) (MIT).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., NVIDIA Corporation, AMD, or Springer Nature / Nature Portfolio. Preprints and software artifacts are self-published independent technical works; any references to third-party tools or hardware denote systems evaluated or used, and all trademarks belong to their respective owners.
