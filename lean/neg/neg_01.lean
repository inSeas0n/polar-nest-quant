-- Negative control 01: false determinant det(G) = 128 (true value is +256)
import PolarNestQuant

example : PolarNestQuant.E8Voronoi.permSign *
    PolarNestQuant.E8Voronoi.diagProd8 PolarNestQuant.E8Voronoi.matL *
    PolarNestQuant.E8Voronoi.diagProd8 PolarNestQuant.E8Voronoi.matU = 128 := by
  decide
