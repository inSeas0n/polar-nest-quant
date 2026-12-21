-- Negative control 10: false NSM ordering claiming scalar Z beats Gosset E_8
import PolarNestQuant

example : ConstellationCore.RatQ.lt PolarNestQuant.QuantGoodness.gZ
    PolarNestQuant.QuantGoodness.gE8 := by
  decide
