import Hyper.ExactFraction
import Hyper.HyperListSemantics
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable

/-!
The field of fractions of `R*`: exact `1/(ε+ω)`, a proved `Field`, still executable.
====================================================================================

`R*` (`Hyper/HyperList.lean`) is only a ring of finite Laurent sums: `ε+ω`
has no inverse there. Here `R*` in canonical form is the carrier of
`ExactFraction`:

* semantics `interpret` into the Laurent algebra `𝔽[ℰ]` (a domain), injective
  on canonical forms; exponents `ℰ = 𝔽 = ℚ(π,e)`, so `ω^π` is a hyperreal;
* order certified against Mathlib's Hahn series `Lex 𝔽⟦ℰ⟧` (index = ε-order,
  compared lexicographically from the most infinite term): the executable sign
  of an `R*` value is `leadSign`, the sign of its leading coefficient.

So `HyperFraction` is a genuine strict ordered field whose `+ - * ⁻¹ = <` all
run (`native_decide`). No `sorry`; the only axioms are those of the coefficient
field `𝔽 = ℚ(π,e)` (`CoefficientBackend`).

The `noncomputable` definitions below (`sem`, `semantics`, `toHahn`,
`ordered`) are the specification only, never executed: see
`notes/computable-vs-noncomputable.md`.
-/

namespace HyperFraction
open Hypers HyperListSemantics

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

/-- Hahn series indexed by ε-order: the term `c·ω^q` sits at index `-q`, so the
lexicographic order (smallest index first) compares the most infinite term first. -/
abbrev Hahn := Lex (HahnSeries 𝔽 ℰ)

noncomputable instance : Field Hahn := inferInstanceAs (Field (HahnSeries 𝔽 ℰ))

/-- `ω^q ↦ X^(-q)`. -/
noncomputable def powerHahn : Multiplicative ℰ →* Hahn where
  toFun q := toLex (HahnSeries.single (-q.toAdd) (1 : 𝔽))
  map_one' := by simp
  map_mul' a b := by
    show toLex (HahnSeries.single (-(a.toAdd + b.toAdd)) (1 : 𝔽)) =
      toLex (HahnSeries.single (-a.toAdd) 1 * HahnSeries.single (-b.toAdd) 1)
    rw [HahnSeries.single_mul_single, neg_add, mul_one]

/-- Laurent expressions as Hahn series. -/
noncomputable def toHahn : Laurent →+* Hahn :=
  AddMonoidAlgebra.liftNCRingHom (HahnSeries.C : 𝔽 →+* HahnSeries 𝔽 ℰ) powerHahn
    fun _ _ => Commute.all _ _

theorem toHahn_single (q : ℰ) (c : 𝔽) :
    toHahn (AddMonoidAlgebra.single q c) = toLex (HahnSeries.single (-q) c) := by
  show AddMonoidAlgebra.liftNC _ _ _ = _
  rw [AddMonoidAlgebra.liftNC_single]
  show (HahnSeries.single 0 c * HahnSeries.single (-q) (1 : 𝔽) : HahnSeries 𝔽 ℰ) =
    HahnSeries.single (-q) c
  exact HahnSeries.single_mul_single.trans (by simp)

theorem toHahn_coeff (z : Laurent) (i : ℰ) : (ofLex (toHahn z)).coeff i = z.coeff (-i) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]; show (ofLex (toHahn a) + ofLex (toHahn b)).coeff i = _
    rw [HahnSeries.coeff_add, ha, hb]; rfl
  | single q c =>
    rw [toHahn_single, ofLex_toLex, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : i = -q
    · simp [h]
    · rw [if_neg h, if_neg]; intro h'; exact h (by rw [h', neg_neg])

theorem toHahn_injective : Function.Injective toHahn := by
  intro z w h
  ext q
  have := toHahn_coeff z (-q)
  rw [h, toHahn_coeff, neg_neg] at this
  exact this.symm

theorem coeffAt_eq_zero_of_gt {l : R*} {e : ℰ} (h : ∀ p, List.Mem p l → p.2 < e) : coeffAt l e = 0 := by
  induction l with
  | nil => exact coeffAt_nil e
  | cons p l ih =>
    rcases p with ⟨c, q⟩
    rw [coeffAt_cons, if_neg (h (c, q) (List.Mem.head _)).ne,
      ih fun p hp => h p (List.Mem.tail _ hp)]; simp

/-- The sign of a canonical list is the sign of its leading coefficient in the Hahn order. -/
theorem leadSign_correct (a : Canonical) : leadSign a.terms = compare (toHahn (sem a)) 0 := by
  have hsorted := simplify_pairwise_lt a.terms
  have hnonzero := simplify_nonzero a.terms
  unfold leadSign sem
  rw [a.normalized] at hsorted hnonzero ⊢
  generalize a.terms = l at hsorted hnonzero
  cases l with
  | nil => simp [interpret]
  | cons p rest =>
    rcases p with ⟨r, e⟩
    have hr : r ≠ 0 := hnonzero (r, e) (List.Mem.head _)
    have hrest : ∀ p, List.Mem p rest → p.2 < e := fun p hp => (List.pairwise_cons.mp hsorted).1 p hp
    have hcoeff (i : ℰ) : (ofLex (toHahn (interpret ((r, e) :: rest)))).coeff i =
        coeffAt ((r, e) :: rest) (-i) := by rw [toHahn_coeff, interpret_apply]
    have hlead : (ofLex (toHahn (interpret ((r, e) :: rest)))).coeff (-e) = r := by
      rw [hcoeff, neg_neg, coeffAt_cons, if_pos rfl, coeffAt_eq_zero_of_gt hrest]; simp
    have habove (j : ℰ) (hj : j < -e) :
        (ofLex (toHahn (interpret ((r, e) :: rest)))).coeff j = 0 := by
      rw [hcoeff]
      apply coeffAt_eq_zero_of_gt
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact lt_neg_of_lt_neg hj
      · exact (hrest p hp).trans (lt_neg_of_lt_neg hj)
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · have : toHahn (interpret ((r, e) :: rest)) < 0 :=
        (HahnSeries.lt_iff _ _).mpr ⟨-e, fun j hj => by rw [habove j hj]; rfl, by
          rw [hlead]; exact hneg⟩
      simp [not_lt.mpr hneg.le, compare_lt_iff_lt.mpr this]
    · have : 0 < toHahn (interpret ((r, e) :: rest)) :=
        (HahnSeries.lt_iff _ _).mpr ⟨-e, fun j hj => by rw [habove j hj]; rfl, by
          rw [hlead]; exact hpos⟩
      simp [hpos, compare_gt_iff_gt.mpr this]

/-- Executable sign of a canonical `R*` value: the sign of its leading term. -/
def canonicalSign (a : Canonical) : Ordering := leadSign a.terms

noncomputable def ordered : ExactFraction.OrderedSemantics semantics Hahn canonicalSign where
  toK := toHahn
  injective := toHahn_injective
  sign_correct := leadSign_correct

instance : ExactFraction.OrderFaithful Canonical canonicalSign := ExactFraction.OrderFaithful.of _ ordered

instance : LinearOrder Hyperreal := ExactFraction.linearOrder canonicalSign
instance : IsStrictOrderedRing Hyperreal := ExactFraction.isStrictOrderedRing canonicalSign

/-- Embed an `R*` value. -/
def ofHyper (x : R*) : Hyperreal := ExactFraction.ofP (canonical x)

def epsilon : Hyperreal := ofHyper Hypers.epsilon
def omega : Hyperreal := ofHyper Hypers.omega

/-- `num/c` for a constant (real) denominator `c`. -/
def divideByConstant (num den : Canonical) : Option Canonical :=
  match den.terms with
  | [(c, q)] => if q = 0 then some (canonical (num.terms.map fun t => (t.1 / c, t.2))) else none
  | _ => none

instance : ToString Hyperreal :=
  ⟨ExactFraction.toStringWith (fun a : Canonical => @toString R* _ a.terms) divideByConstant⟩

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

-- Exponents are in 𝔽 = ℚ(π,e): `ω^π` is an exact hyperreal.
/-- `c·ω^q` for any coefficient and exponent in 𝔽. -/
def monomial (c q : 𝔽) : Hyperreal := ofHyper [(c, q)]
def omegaPow (q : 𝔽) : Hyperreal := monomial 1 q
open CoefficientBackend (pi e) in
example : omegaPow pi * omegaPow (-pi) = 1 := by native_decide
open CoefficientBackend (pi e) in
example : omegaPow 3 < omegaPow pi ∧ omegaPow pi < omegaPow 4 := by native_decide
open CoefficientBackend (pi e) in
example : monomial 1000000 e < omegaPow pi := by native_decide
open CoefficientBackend (pi e) in
example : (omegaPow pi + omegaPow e)⁻¹ * omegaPow pi < 1 := by native_decide
open CoefficientBackend (pi e) in
#eval toString ((omegaPow pi + 1)⁻¹ * omegaPow (pi - e))
end HyperFraction

#print axioms HyperFraction.instIsStrictOrderedRingHyperreal
