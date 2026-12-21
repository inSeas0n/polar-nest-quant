-- Negative control 09: false Construction-D determinant exceeding bottom lattice 2N
import PolarNestQuant

example : PolarNestQuant.PolarConstrD.log2DetConstrD 16 4 8 > 32 := by
  decide
