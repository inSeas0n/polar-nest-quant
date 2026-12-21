# PolarNestQuant — Agent Guide

- **Scope:** Standalone Pure-Init Lean `4.37.0` formalization + Python/NumPy + C++20 AVX-512 + CUDA `sm_89` NVRTC engine for Polar Lattice Quantization Goodness (`arXiv:2405.04051`) and NestQuant Voronoi Codes & QA-LDLQ (`arXiv:2502.09720`).
- **Lean Axiom Wall:** Every owned theorem in `lean/PolarNestQuant/*.lean` MUST stay strictly `<= {propext, Quot.sound}` (`0` Mathlib4, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`). Never modify `lean/Vendor/ConstellationCoreSingle.lean` (pinned at 2,466 LOC, SHA-256 `b0d56d27bb430b7f0c67a993888b2a38a86057e965a201764f13cbce04540623`).
- **Verify Commands (Sequential):**
  1. `cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean`
  2. `for f in lean/neg/neg_*.lean; do ! (cd lean && lake env lean -D warningAsError=true -D warn.sorry=true "${f#lean/}"); done`
  3. `ruff check . && pytest -q`
  4. `python -m polarnestquant.cli verify-golden --golden artifacts/golden_vectors.json`
- **Cross-ISA Parity:** Maintain strict zero-FMA (`-ffp-contract=off`, `/fp:precise`, `--fmad=false`) and Euclidean `floor_div`/`floor_mod` across Lean, Python, C++20, and CUDA so all 31 golden vectors and fused `2E_8` Voronoi dequantize-GEMV stay 0-ULP bit-exact.
- **Line Endings & Integrity:** Keep all tracked text files LF (`\n`) and regenerate `SHA256SUMS.txt` after edits.
