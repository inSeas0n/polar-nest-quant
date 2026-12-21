-- Negative control 04: false inverse scaling G * (4*G^-1) = 2 * I_8
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.matMul8
    PolarNestQuant.E8Voronoi.matG PolarNestQuant.E8Voronoi.matGInv4
    ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := by
  decide
