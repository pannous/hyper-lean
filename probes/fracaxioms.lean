import Hyper.ComputablePiEOrder
open ComputableFractionAttempt
-- ℚ(π,e) field: no axioms beyond Lean's; its order adds the two trust axioms.
#print axioms ExactFraction.instFieldFrac
#print axioms ComputablePiEOrder.instIsStrictOrderedRingFraction
