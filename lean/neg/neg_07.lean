-- Negative control 07: false naive LDLQ beats QA-LDLQ Schur floor
import PolarNestQuant

example : PolarNestQuant.QALDLQ.naiveLossScaled 10 3 7 <
    PolarNestQuant.QALDLQ.schurFloorScaled 10 3 7 := by
  decide
