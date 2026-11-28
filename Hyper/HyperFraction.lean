import Hyper.ExactFraction
import Hyper.HyperListBridge

/-!
The field of fractions of `R*`: exact `1/(ε+ω)`, a proved `Field`, still executable.
====================================================================================

`R*` (`Hyper/HyperList.lean`) is only a ring of finite Laurent sums: `ε+ω`
has no inverse there. Here `R*` in canonical form is the carrier of
`ExactFraction`:

* semantics `interpret` into the Laurent algebra `𝔽[ℚ]` (a domain), injective
  on canonical forms;
* order certified against `HyperAlgebraic.Number`: the executable sign of an
  `R*` value is `leadSign`, proved correct by `HyperListBridge.leadSign_cases`.

So `HyperFraction` is a genuine strict ordered field whose `+ - * ⁻¹ = <` all
run (`native_decide`). No `sorry`; the only axioms are those of the coefficient
field `𝔽 = ℚ(π,e)` (`CoefficientBackend`).

The `noncomputable` definitions below (`sem`, `semantics`, `toNumberHom`,
`ordered`) are the specification only, never executed: see
`notes/computable-vs-noncomputable.md`.
-/

namespace HyperFraction
open Hypers HyperListSemantics HyperListBridge

/-- An `R*` value stored in canonical form, so ordinary `=` is value equality. -/
structure Canonical where
  terms : List (𝔽 × ℰ)
  normalized : simplify terms = terms

/-- `List` equality on canonical forms. -/
instance : DecidableEq Canonical := fun a b =>
  if h : @Eq (List (𝔽 × ℰ)) a.terms b.terms then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun hab => h (congrArg Canonical.terms hab))

def canonical (x : R*) : Canonical := ⟨simplify x, simplify_idempotent x⟩

instance : Zero Canonical := ⟨canonical []⟩
instance : One Canonical := ⟨canonical [(1, 0)]⟩
instance : Add Canonical := ⟨fun a b => canonical (fieldAdd a.terms b.terms)⟩
instance : Neg Canonical := ⟨fun a => canonical (fieldNeg a.terms)⟩
instance : Mul Canonical := ⟨fun a b => canonical (fieldMul a.terms b.terms)⟩
instance : RatCast Canonical := ⟨fun q => canonical [((q : 𝔽), 0)]⟩

noncomputable def sem (a : Canonical) : Laurent := interpret a.terms

theorem sem_canonical (x : R*) : sem (canonical x) = interpret x := interpret_simplify x

theorem sem_injective : Function.Injective sem := by
  intro a b h
  have : a.terms = b.terms := by
    rw [← a.normalized, ← b.normalized]
    exact simplify_eq_of_coeffAt_eq ((interpret_eq_iff _ _).mp h)
  cases a; cases b; simp_all

theorem interpret_single (c : 𝔽) (q : ℰ) :
    interpret [(c, q)] = AddMonoidAlgebra.single q c := by simp [interpret]

noncomputable def semantics : ExactFraction.Semantics Canonical Laurent where
  sem := sem
  injective := sem_injective
  map_zero := (sem_canonical _).trans rfl
  map_one := by
    rw [show (1 : Canonical) = canonical [(1, 0)] from rfl, sem_canonical, interpret_single]; rfl
  map_add a b := (sem_canonical _).trans (interpret_add _ _)
  map_mul a b := (sem_canonical _).trans (interpret_mul _ _)
  map_neg a := (sem_canonical _).trans (interpret_neg _)
  map_ratCast q := by
    show interpret (simplify [((q : 𝔽), 0)]) = _
    rw [interpret_simplify, interpret_single]
    rw [AddMonoidAlgebra.coe_algebraMap]; simp

instance : ExactFraction.Faithful Canonical := ExactFraction.Faithful.of semantics

/-- The field of fractions of `R*`. -/
abbrev Hyperreal := ExactFraction.Frac Canonical

/-- Laurent expressions read as algebraic hyperreals. -/
noncomputable def toNumberHom : Laurent →+* HyperAlgebraic.Number :=
  laurentGerm.codRestrict _ laurentGerm_mem

theorem toNumberHom_interpret (x : R*) : toNumberHom (interpret x) = toNumber x := rfl

/-- Every Laurent element is presented by some list. -/
theorem exists_interpret (z : Laurent) : ∃ x : R*, interpret x = z := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨[], rfl⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact ⟨fieldAdd x y, interpret_add x y⟩
  | single q c => exact ⟨[(c, q)], interpret_single c q⟩

theorem toNumberHom_injective : Function.Injective toNumberHom := by
  intro z w h
  obtain ⟨x, rfl⟩ := exists_interpret z
  obtain ⟨y, rfl⟩ := exists_interpret w
  exact (interpret_eq_iff x y).mpr ((toNumber_eq_iff x y).mp h)

theorem leadSign_correct (x : R*) : leadSign x = compare (toNumber x) 0 := by
  rcases leadSign_cases x with ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx⟩ <;> rw [h]
  · rw [hx]; exact compare_eq_iff_eq.mpr rfl |>.symm
  · exact (compare_lt_iff_lt.mpr hx).symm
  · exact (compare_gt_iff_gt.mpr hx).symm

/-- Executable sign of a canonical `R*` value: the sign of its leading term. -/
def canonicalSign (a : Canonical) : Ordering := leadSign a.terms

noncomputable def ordered :
    ExactFraction.OrderedSemantics semantics HyperAlgebraic.Number canonicalSign where
  toK := toNumberHom
  injective := toNumberHom_injective
  sign_correct a := leadSign_correct a.terms

instance : ExactFraction.OrderFaithful Canonical canonicalSign := ExactFraction.OrderFaithful.of _ ordered

instance : LinearOrder Hyperreal := ExactFraction.linearOrder canonicalSign
instance : IsStrictOrderedRing Hyperreal := ExactFraction.isStrictOrderedRing canonicalSign

/-- Embed an `R*` value. -/
def ofHyper (x : R*) : Hyperreal := ExactFraction.ofP (canonical x)

def epsilon : Hyperreal := ofHyper Hypers.epsilon
def omega : Hyperreal := ofHyper Hypers.omega

instance : ToString Hyperreal :=
  ⟨ExactFraction.toStringWith (fun a : Canonical => @toString R* _ a.terms)⟩

end HyperFraction

namespace HyperFraction
open Hypers
-- The motivating case: `1/(ε+ω)` is an exact inverse, checked by evaluation.
example : (epsilon + omega)⁻¹ * (epsilon + omega) = 1 := by native_decide
example : epsilon * omega = 1 := by native_decide
example : 0 < (epsilon + omega)⁻¹ := by native_decide
example : (epsilon + omega)⁻¹ < epsilon := by native_decide
example : (omega - 1)⁻¹ ≠ epsilon := by native_decide
#eval toString ((epsilon + omega)⁻¹ * omega)
end HyperFraction

#print axioms HyperFraction.instIsStrictOrderedRingHyperreal
