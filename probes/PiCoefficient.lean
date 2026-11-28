import Hyper.HyperReal
open Hypers
open CoefficientBackend (pi e)

-- π and e as genuine coefficients of hyperreals, decided exactly.
#eval embedQ pi * ε + embedQ e * ω
example : embedQ e * ε < embedQ pi * ε := by native_decide        -- e·ε < π·ε
example : embedQ pi * ε < embedQ (1/1000000 : ℚ) := by native_decide -- π·ε still infinitesimal
example : (embedQ (pi + e))⁻¹ * embedQ (pi + e) = 1 := by native_decide -- monomial inverse with ℚ(π,e) coefficient
example : st (embedQ pi + ε) = embedQ pi := by native_decide
