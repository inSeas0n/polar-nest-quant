-- Negative control 08: false multi-scale beta-union granular cost >= outer scale
import PolarNestQuant

example : PolarNestQuant.QALDLQ.betaUnionTwoCost 2 5 6 4 100 ≥ 25 := by
  decide
