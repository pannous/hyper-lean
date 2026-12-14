import Hyper.CoefficientBackend
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Algebra.MonoidAlgebra.Basic
open HahnSeries
abbrev F := CoefficientBackend.Active
abbrev H := Lex (HahnSeries F F)
noncomputable instance : Field H := inferInstanceAs (Field (HahnSeries F F))
example : LinearOrder H := inferInstance
example : IsStrictOrderedRing H := inferInstance
#check @HahnSeries.single_mul_single
#check @HahnSeries.C
#check @AddMonoidAlgebra.liftNCRingHom
