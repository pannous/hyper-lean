import Hyper.MixedPeriods.Specialization

open Polynomial

example : ¬ ∃ φ : ℚ[X] ⧸ RingHom.ker (Polynomial.evalRingHom (2 : ℚ)) →+* ℚ[X],
    φ.comp (Ideal.Quotient.mk _) = RingHom.id _ :=
  MixedPeriods.polynomial_identity_does_not_descend 2

#print axioms MixedPeriods.phaseMap_descends_iff
#print axioms MixedPeriods.phaseMap_descends_of_division
#print axioms MixedPeriods.no_descent_of_witness
#print axioms MixedPeriods.polynomial_identity_does_not_descend
