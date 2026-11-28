import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
The algebraic obstruction to descending a phase map to numerical values.
This module has no dependency on Hyper's conjectural real coefficient backend.
-/

namespace MixedPeriods

open Polynomial

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

theorem phaseMap_descends_iff (ev : A →+* B) (phase : A →+* R) :
    (∃ φ : A ⧸ RingHom.ker ev →+* R,
      φ.comp (Ideal.Quotient.mk _) = phase) ↔
    RingHom.ker ev ≤ RingHom.ker phase := by
  constructor
  · rintro ⟨φ, hφ⟩ a ha
    change phase a = 0
    rw [← hφ]
    change φ (Ideal.Quotient.mk (RingHom.ker ev) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro h
    exact ⟨Ideal.Quotient.lift _ phase (fun a ha => h ha), rfl⟩

theorem phaseMap_descends (ev : A →+* B) (phase : A →+* R)
    (h : RingHom.ker ev ≤ RingHom.ker phase) :
    ∃ φ : A ⧸ RingHom.ker ev →+* R,
      φ.comp (Ideal.Quotient.mk _) = phase :=
  (phaseMap_descends_iff ev phase).mpr h

/-- Division by an element killed by the phase map is sufficient for descent.
The analytic work is to establish this divisibility inside the admissible ring. -/
theorem phaseMap_descends_of_division (ev : A →+* B) (phase : A →+* R)
    (u : A) (hu : phase u = 0)
    (hdivision : ∀ f : A, ev f = 0 → ∃ g : A, f = u * g) :
    ∃ φ : A ⧸ RingHom.ker ev →+* R,
      φ.comp (Ideal.Quotient.mk _) = phase := by
  apply phaseMap_descends
  intro f hf
  obtain ⟨g, rfl⟩ := hdivision f hf
  change phase (u * g) = 0
  rw [map_mul, hu, zero_mul]

/-- A vanishing value with a nonzero phase image prevents descent. -/
theorem no_descent_of_witness (ev : A →+* B) (phase : A →+* R)
    (f : A) (hev : ev f = 0) (hphase : phase f ≠ 0) :
    ¬ ∃ φ : A ⧸ RingHom.ker ev →+* R,
      φ.comp (Ideal.Quotient.mk _) = phase := by
  intro h
  exact hphase ((phaseMap_descends_iff ev phase).mp h hev)

/-- If the coefficient ring already contains the evaluation point, retaining
the formal variable cannot descend through evaluation. -/
theorem polynomial_identity_does_not_descend [Nontrivial R] (c : R) :
    ¬ ∃ φ : R[X] ⧸ RingHom.ker (Polynomial.evalRingHom c) →+* R[X],
      φ.comp (Ideal.Quotient.mk _) = RingHom.id _ := by
  apply no_descent_of_witness (Polynomial.evalRingHom c) (RingHom.id _)
    (Polynomial.X - Polynomial.C c)
  · simp
  · simpa only [RingHom.id_apply, sub_ne_zero] using Polynomial.X_ne_C c

end MixedPeriods
