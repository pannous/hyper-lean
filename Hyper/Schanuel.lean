/-
  Schanuel's theorem: the one external theorem behind wap's exact reals.
  =======================================================================

  wap's exact reals (`lib/reals.wap`) compare sums of terms `c · √r · π^a · e^x` structurally: two
  sums are equal only when their terms match. That is exact because the monomials `π^a · e^x`, for
  distinct pairs `(a, x)`, are linearly independent over the algebraic numbers. That follows from
  Schanuel's theorem: take a ℚ-basis `c₁ … cₘ` of all exponents `x` that occur (closed downward
  through the exponent tower) together with `iπ`; the `m + 1` numbers are ℚ-linearly independent,
  so `ℚ(c, iπ, e^c, -1)` has transcendence degree at least `m + 1`. That field is algebraic over
  `ℚ(iπ, e^c)` once the exponents `c` are (inductively, down the tower), so `π, e^c₁ … e^cₘ` are
  algebraically independent. Lindemann–Weierstrass is the special case of algebraic exponents.
  The radicands `√r` are independent by Besicovitch (`Hyper/PiERadicalField.lean`).
-/
import Mathlib

namespace Schanuel

open Complex

/-- **Schanuel's theorem**, kept as an axiom only because Mathlib does not have it formalized
    yet: for `ℚ`-linearly independent complex numbers `z₁ … zₙ`, the field
    `ℚ(z₁ … zₙ, e^z₁ … e^zₙ)` has transcendence degree at least `n` over `ℚ`.

    Proven December 2026 in OpenAI's release "Arithmetic tensor geometry, periods and
    transcendence" (scope document:
    https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md),
    formalized there as `OAI.NumberTheory.Transcendence.schanuel` in
    `lean/ComparatorChallenges/Schanuel.lean`, with the same statement as `schanuel_conjecture` in
    google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/Schanuel.lean`). Andrew
    Sutherland reports independent kernel checks of the release: https://math.mit.edu/~drew/schanuel/

    The statement below is that one, word for word. -/
axiom schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    n ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))

end Schanuel
