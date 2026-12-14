/-
  π and e algebraically independent — the one assumption, isolated.
  ===================================================================

  `Hyper/PiEFieldDomain.lean` and `Hyper/ComputableFractionAttempt.lean`
  build `Fraction = ℚ(π, e)` as a genuine field with formal, free generators.
  None of that needs any fact about the real numbers π and e.

  The assumption is needed only to say that this formal field *is* the
  subfield ℚ(π, e) ⊂ ℝ, i.e. that no nonzero formal expression evaluates to
  the real number 0. This follows from "π and e are algebraically
  independent over ℚ", proved externally in the December 2026 release
  cited below (stated here for Laurent monomials with rational
  exponents `π^a·e^b`; adjoining roots `π^(1/n)` keeps the transcendence
  degree, so this is equivalent to the classical statement).

  ⚠️ If this axiom is ever refuted (some P(π,e) = 0 with P ≠ 0), only the
  results in this file break: the formal field stays a field, but it would
  then denote something strictly larger than ℚ(π,e), and `toReal` would not
  exist. The fix would be to quotient by the ideal of relations.
-/
import Hyper.ComputableFractionAttempt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace ComputableFractionAttempt

open Real

/-- `(a, b) ↦ π^a · e^b`, a monoid hom since both bases are positive. -/
def monomialValue : Multiplicative (ℚ × ℚ) →* ℝ where
  toFun k := π ^ ((k.toAdd.1 : ℚ) : ℝ) * (exp 1) ^ ((k.toAdd.2 : ℚ) : ℝ)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Rat.cast_add]
    rw [rpow_add pi_pos, rpow_add (exp_pos 1)]; ring

/-- Real value of a formal Laurent polynomial in π, e. -/
def realValue : GroupPoly →ₐ[ℚ] ℝ := AddMonoidAlgebra.lift ℚ ℝ (ℚ × ℚ) monomialValue

/-- **External theorem, retained locally as an axiom:** π and e are algebraically independent over ℚ,
    in the form our representation uses — distinct monomials `π^a e^b` are
    linearly independent over ℚ, so evaluation is injective.

    Schanuel's conjecture has an external Lean proof in OpenAI's December 2026 release.
    The directly relevant result is
    `OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi`, proving
    `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`:
    https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean

    Andrew Sutherland reports independent kernel checks and an axiom audit using only
    `propext`, `Classical.choice`, and `Quot.sound` (consulted 2026-12-14):
    https://math.mit.edu/~drew/schanuel/

    A source link does not import a proof. This declaration remains an assumption in
    Hyper until the external module is imported and its polynomial statement is adapted
    to our rational-exponent `realValue`. See `notes/computable-number-systems.md`.
    `#print axioms fractionToReal_injective` therefore still reports this axiom. -/
axiom pi_e_algebraically_independent : Function.Injective realValue

/-- Every formal fraction denotes a unique real number. -/
def toReal : ExactG →+* ℝ :=
  IsFractionRing.lift (A := GroupPoly) (K := ExactG)
    (g := realValue.toRingHom) pi_e_algebraically_independent

def fractionToReal (x : Fraction) : ℝ := toReal (denote x)

theorem fractionToReal_injective : Function.Injective fractionToReal :=
  toReal.injective.comp denote_injective

theorem fractionToReal_add (x y : Fraction) :
    fractionToReal (x + y) = fractionToReal x + fractionToReal y := by
  simp [fractionToReal, denote_add]
theorem fractionToReal_mul (x y : Fraction) :
    fractionToReal (x * y) = fractionToReal x * fractionToReal y := by
  simp [fractionToReal, denote_mul]
theorem fractionToReal_inv (x : Fraction) : fractionToReal x⁻¹ = (fractionToReal x)⁻¹ := by
  simp [fractionToReal, denote_inv, map_inv₀]

theorem fractionToReal_ofPoly (p : PiEField) :
    fractionToReal (ofPoly p) = realValue (PiEField.toAlg p) := by
  show toReal (ExactFraction.denote polySemantics (ExactFraction.ofP (normalize p))) = _
  rw [ExactFraction.denote_ofP, ExactFraction.embed]
  show IsFractionRing.lift _ (algebraMap GroupPoly ExactG (toGroupAlgebra (normalize p))) = _
  rw [IsFractionRing.lift_algebraMap, toGroupAlgebra_normalize]; rfl

theorem fractionToReal_monomial (c a b : ℚ) :
    fractionToReal (ofPoly [(c, a, b)]) = c * (π ^ (a : ℝ) * exp 1 ^ (b : ℝ)) := by
  rw [fractionToReal_ofPoly]
  simp [PiEField.toAlg, PiEField.key, realValue, AddMonoidAlgebra.lift_single, monomialValue,
    Algebra.smul_def]

theorem fractionToReal_pi : fractionToReal ComputableFractionAttempt.pi = π := by
  have := fractionToReal_monomial 1 1 0; simp at this; exact this
theorem fractionToReal_e : fractionToReal ComputableFractionAttempt.e = exp 1 := by
  have := fractionToReal_monomial 1 0 1; simp at this; exact this

theorem fractionToReal_zero : fractionToReal 0 = 0 := by simp [fractionToReal, denote_zero]
theorem fractionToReal_one : fractionToReal 1 = 1 := by simp [fractionToReal, denote_one]
theorem fractionToReal_neg (x : Fraction) : fractionToReal (-x) = -fractionToReal x := by
  simp [fractionToReal, denote_neg]
theorem fractionToReal_sub (x y : Fraction) :
    fractionToReal (x - y) = fractionToReal x - fractionToReal y := by
  show fractionToReal (x + -y) = _
  rw [fractionToReal_add, fractionToReal_neg, sub_eq_add_neg]

/-- `fractionToReal` bundled as a ring homomorphism. -/
def fractionToRealHom : Fraction →+* ℝ where
  toFun := fractionToReal
  map_one' := fractionToReal_one
  map_mul' := fractionToReal_mul
  map_zero' := fractionToReal_zero
  map_add' := fractionToReal_add

/-- Real value of a canonical polynomial. -/
theorem toReal_embed (p : PolyNF) : toReal (embed p) = realValue (toGroupAlgebra p) :=
  IsFractionRing.lift_algebraMap _ _

theorem realValue_ne_zero {p : PolyNF} (hp : p ≠ 0) : realValue (toGroupAlgebra p) ≠ 0 := by
  rw [← toReal_embed]; exact (map_ne_zero toReal).mpr (embed_ne_zero hp)

end ComputableFractionAttempt
