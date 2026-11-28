import Hyper.ComputableFractionAttempt
import Hyper.ComputablePiEOrder

/-!
Single selection point for the standard coefficient field.

`Active` is the computable `ℚ(π,e)` field; switching back to `ℚ` is the
one-line change documented below.
-/

namespace CoefficientBackend

abbrev Rational := ℚ
abbrev PiE := ComputableFractionAttempt.Fraction

/-- Formal generators, with executable arithmetic and numeric order. -/
def pi : PiE := ComputablePiEOrder.pi
def e : PiE := ComputablePiEOrder.e

/- The active coefficient field: computable `ℚ(π,e)`. To go back to plain
`ℚ`, set `Active := Rational` and `toReal := Rat.castHom ℝ` (then
`toReal_lt_toReal` is `Rat.cast_lt`). -/
abbrev Active := PiE

/-- Real reading of the active coefficients: an order-embedding ring hom.
    For `PiE` it rests on the axiom that π and e are algebraically independent. -/
noncomputable def toReal : Active →+* ℝ := ComputableFractionAttempt.fractionToRealHom

theorem toReal_lt_toReal {a b : Active} : toReal a < toReal b ↔ a < b :=
  ComputablePiEOrder.fractionToReal_lt.symm

theorem toReal_injective : Function.Injective toReal := toReal.injective

end CoefficientBackend
