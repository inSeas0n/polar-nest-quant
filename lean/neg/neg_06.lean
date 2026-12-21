-- Negative control 06: false Voronoi no-overload claim on overloaded codeword
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.voronoiOverload 4 ⟨3, 2, 3, -2, 3, -3, 2, 1⟩ = false := by
  decide
