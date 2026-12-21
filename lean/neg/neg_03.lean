-- Negative control 03: false 2E_8 membership on same-parity sum ≡ 2 (mod 4) vector
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.is2E8Bool ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ = true := by
  decide
