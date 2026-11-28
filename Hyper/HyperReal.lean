import Hyper.HyperFraction
import Hyper.HyperClass

/-!
`HyperReal` — Protocol name for the idea of abstract hyperreal numbers 

The project has explored several representations (`HyperList`, `HyperFun`,
`HyperGeneral`, `HyperKeisler`, ...). `HyperList` is currently the most
developed — canonical sorted normal form, decidable equality/order, 50+
proved lemmas, gauging and standard-part facts — so it is treated as the
reference model here.

Other code should depend on "the hyperreal model" by importing this file and
using `HyperReal`/`ε`/`ω`, rather than importing `HyperList` directly. If a
different backend ever supersedes it as reference, only the `abbrev` below
needs to change — call sites don't.

This file also supplies the one instance that makes the reference model
usable through the implementation-independent interface: once
`IsHyperReal HyperReal` exists, every generic fact in `Hyper/HyperBasics.lean`
holds for it automatically, with no re-proof.
-/

namespace Hypers

/-- The one hyperreal type: the field of fractions of `HyperList` (`Hyper/HyperFraction.lean`),
    coefficients in the computable field `𝔽 = ℚ(π,e)` (`Hyper/CoefficientBackend.lean`).
    A proved strict ordered field — `1/(ε+ω)` is exact — and still executable. -/
abbrev HyperReal := HyperFraction.Hyperreal

/-- Every `HyperList` value is a hyperreal. -/
instance : Coe HyperList HyperReal := ⟨HyperFraction.ofHyper⟩

end Hypers

export Hypers (HyperReal)

open Hypers

instance : IsHyperReal HyperReal where
  eps := HyperFraction.epsilon
  omega := HyperFraction.omega
  eps_pos := by native_decide
  eps_lt_one := by native_decide
  eps_lt_omega := by native_decide
  eps_sq_lt_eps := by native_decide
  eps_mul_omega := by native_decide
  omega_mul_eps := by native_decide
  eps_add_eps := by native_decide
  eps_add_eps_add_eps := by native_decide
  omega_add_omega := by native_decide
  eps_sub_eps := by native_decide
  neg_eps_add_eps := by native_decide
  eps_add_zero := by native_decide
  zero_add_omega := by native_decide
  eps_sq_ne_eps := by native_decide
  eps_ne_zero := by native_decide
  eps_ne_omega := by native_decide
  eps_ne_one := by native_decide
