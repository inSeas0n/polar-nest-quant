-- Negative control 02: false 2E_8 membership on mixed-parity vector
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.is2E8Bool ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ = true := by
  decide
