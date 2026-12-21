-- Negative control 05: false Conway-Sloane decoder output (non-2E_8 claim)
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.decode2E8Scaled 4 ⟨7, 1, 0, 0, 0, 0, 0, 0⟩ =
    ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide
