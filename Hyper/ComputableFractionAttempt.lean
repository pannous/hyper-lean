import Hyper.PiEFieldDomain
import Hyper.ExactFraction
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
The computable `ℚ(π,e)` field: the active coefficient backend.

The runtime carrier is the existing executable sparse-list normal form.  For
proofs only, `toGroupAlgebra` interprets it in Mathlib's group algebra
`ℚ[ℚ × ℚ]`, which is known to have no zero divisors.  The connection is
proved in `Hyper/PiEFieldDomain.lean` (injective on canonical forms, a ring
homomorphism), and `denote : Fraction → FractionRing ℚ[ℚ×ℚ]` is injective
and homomorphic. The fraction-field construction itself is the generic
`Hyper/ExactFraction.lean`, shared with `HyperReal`: `Field Fraction` is a
genuine Mathlib field with no axioms and no `sorry`, while `+ * ⁻¹ =` stay
executable (`native_decide`). Why the `noncomputable` semantics is harmless:
`notes/computable-vs-noncomputable.md`.
-/

namespace ComputableFractionAttempt

/-- Sparse Laurent polynomials whose stored list is in canonical form. -/
structure PolyNF where
  terms : PiEField
  normalized : PiEField.simplify terms = terms

instance : DecidableEq PolyNF := fun a b =>
  if h : a.terms = b.terms then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun hab => h (congrArg PolyNF.terms hab))

/-- Proved in `Hyper/PiEFieldDomain.lean`. -/
theorem simplify_idempotent (p : PiEField) :
    PiEField.simplify (PiEField.simplify p) = PiEField.simplify p :=
  PiEField.simplify_idempotent p

def normalize (p : PiEField) : PolyNF :=
  ⟨PiEField.simplify p, simplify_idempotent p⟩

instance : Zero PolyNF := ⟨normalize 0⟩
instance : One PolyNF := ⟨normalize 1⟩
instance : Add PolyNF := ⟨fun p q => normalize (p.terms + q.terms)⟩
instance : Neg PolyNF := ⟨fun p => normalize (-p.terms)⟩
instance : Sub PolyNF := ⟨fun p q => p + -q⟩
instance : Mul PolyNF := ⟨fun p q => normalize (p.terms * q.terms)⟩

/-- Proof-only semantic model. Its keys are the `(πExp,eExp)` pairs. -/
abbrev GroupPoly := AddMonoidAlgebra ℚ (ℚ × ℚ)

noncomputable def toGroupAlgebra (p : PolyNF) : GroupPoly := PiEField.toAlg p.terms

/- Formerly axioms; now consequences of `Hyper/PiEFieldDomain.lean`. -/
theorem toGroupAlgebra_injective : Function.Injective toGroupAlgebra := by
  intro p q h
  have : p.terms = q.terms := by
    rw [← p.normalized, ← q.normalized]; exact PiEField.simplify_eq_of_toAlg_eq h
  cases p; cases q; simp_all

theorem toGroupAlgebra_normalize (p : PiEField) :
    toGroupAlgebra (normalize p) = PiEField.toAlg p := PiEField.toAlg_simplify p

theorem toGroupAlgebra_zero : toGroupAlgebra 0 = 0 :=
  (toGroupAlgebra_normalize 0).trans PiEField.toAlg_zero

theorem toGroupAlgebra_one : toGroupAlgebra 1 = 1 := by
  show toGroupAlgebra (normalize 1) = 1
  rw [toGroupAlgebra_normalize]
  show PiEField.toAlg [(1, 0, 0)] = 1
  simp [PiEField.toAlg, PiEField.key, AddMonoidAlgebra.one_def]; rfl

theorem toGroupAlgebra_mul (p q : PolyNF) :
    toGroupAlgebra (p * q) = toGroupAlgebra p * toGroupAlgebra q :=
  (toGroupAlgebra_normalize _).trans (PiEField.toAlg_mul _ _)

theorem toGroupAlgebra_add (p q : PolyNF) :
    toGroupAlgebra (p + q) = toGroupAlgebra p + toGroupAlgebra q :=
  (toGroupAlgebra_normalize _).trans (PiEField.toAlg_add _ _)

theorem toGroupAlgebra_neg (p : PolyNF) : toGroupAlgebra (-p) = -toGroupAlgebra p :=
  (toGroupAlgebra_normalize _).trans (PiEField.toAlg_neg _)

/-- The executable canonical carrier has no zero divisors, certified by its
    injection into Mathlib's domain-valued group algebra. -/
instance : NoZeroDivisors PolyNF :=
  Function.Injective.noZeroDivisors
    toGroupAlgebra
    toGroupAlgebra_injective
    toGroupAlgebra_zero
    toGroupAlgebra_mul

theorem mul_ne_zero {p q : PolyNF} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  _root_.mul_ne_zero hp hq

instance : RatCast PolyNF := ⟨fun q => normalize [(q, 0, 0)]⟩

theorem toGroupAlgebra_ratCast (q : ℚ) :
    toGroupAlgebra (q : PolyNF) = algebraMap ℚ GroupPoly q := by
  show toGroupAlgebra (normalize [(q, 0, 0)]) = _
  rw [toGroupAlgebra_normalize]
  simp [PiEField.toAlg, PiEField.key, AddMonoidAlgebra.coe_algebraMap]; rfl

/-- Faithful semantics of canonical polynomials in Mathlib's domain `ℚ[ℚ×ℚ]`. -/
noncomputable def polySemantics : ExactFraction.Semantics PolyNF GroupPoly where
  sem := toGroupAlgebra
  injective := toGroupAlgebra_injective
  map_zero := toGroupAlgebra_zero
  map_one := toGroupAlgebra_one
  map_add := toGroupAlgebra_add
  map_mul := toGroupAlgebra_mul
  map_neg := toGroupAlgebra_neg
  map_ratCast := toGroupAlgebra_ratCast

instance : ExactFraction.Faithful PolyNF := ExactFraction.Faithful.of polySemantics

/-- `ℚ(π,e)`: the executable, proved field of fractions (`Hyper/ExactFraction.lean`). -/
abbrev Fraction := ExactFraction.Frac PolyNF

abbrev ExactG := FractionRing GroupPoly

noncomputable abbrev embed (p : PolyNF) : ExactG := ExactFraction.embed polySemantics p

/-- The denotation of a fraction; injective, so laws transfer from `ExactG`. -/
noncomputable abbrev denote : Fraction → ExactG := ExactFraction.denote polySemantics

theorem denote_injective : Function.Injective denote := ExactFraction.denote_injective _
theorem denote_zero : denote 0 = 0 := ExactFraction.denote_zero _
theorem denote_one : denote 1 = 1 := ExactFraction.denote_one _
theorem denote_add (x y : Fraction) : denote (x + y) = denote x + denote y :=
  ExactFraction.denote_add _ x y
theorem denote_mul (x y : Fraction) : denote (x * y) = denote x * denote y :=
  ExactFraction.denote_mul _ x y
theorem denote_neg (x : Fraction) : denote (-x) = -denote x := ExactFraction.denote_neg _ x
theorem denote_inv (x : Fraction) : denote x⁻¹ = (denote x)⁻¹ := ExactFraction.denote_inv _ x
theorem embed_ne_zero {p : PolyNF} (hp : p ≠ 0) : embed p ≠ 0 := ExactFraction.embed_ne_zero _ hp

private def exponentString (base : String) (q : ℚ) : String :=
  if q = 0 then "" else if q = 1 then base else s!"{base}^{q}"

private def termString (t : PETerm) : String :=
  let gens := exponentString "π" t.2.1 ++ exponentString "e" t.2.2
  if gens = "" then toString t.1
  else if t.1 = 1 then gens else if t.1 = -1 then "-" ++ gens else s!"{t.1}{gens}"

def polyString (p : PolyNF) : String :=
  match p.terms with
  | [] => "0"
  | ts => (" + ".intercalate (ts.map termString)).replace " + -" " - "

/-- `num/c` for a constant denominator `c`. -/
def divideByConstant (num den : PolyNF) : Option PolyNF :=
  match den.terms with
  | [(c, 0, 0)] => some (normalize (num.terms.map fun t => (t.1 / c, t.2)))
  | _ => none

/-- Display only: shows the stored representative (not gcd-reduced). -/
def fractionString : Fraction → String := ExactFraction.toStringWith polyString divideByConstant

instance : ToString Fraction := ⟨fractionString⟩
instance : Repr Fraction := ⟨fun x _ => fractionString x⟩

def ofRat (q : ℚ) : Fraction := ExactFraction.ofRat q

instance : Coe ℚ Fraction := ⟨ofRat⟩
instance : Coe ℤ Fraction := ⟨fun z => ofRat z⟩
instance : Coe ℕ Fraction := ⟨fun n => ofRat n⟩

def ofPoly (p : PiEField) : Fraction := ExactFraction.ofP (normalize p)

def pi : Fraction := ofPoly PiEField.piGen
def e : Fraction := ofPoly PiEField.eGen

-- Executable, exact, and now backed by a proved `Field` instance.
example : (pi + e)⁻¹ * (pi + e) = 1 := by native_decide
example : pi / (pi + e) * (pi + e) = pi := by native_decide
example : (pi + e)⁻¹ ≠ (pi - e)⁻¹ := by native_decide
example : (pi * pi - e * e) / (pi - e) = pi + e := by native_decide
example : pi - pi = 0 := by native_decide
-- Proved, not evaluated: generic field facts now hold for every value.
example (x : Fraction) (hx : x ≠ 0) : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
example : (pi + e) * (pi + e)⁻¹ = 1 :=
  mul_inv_cancel₀ (by native_decide)

end ComputableFractionAttempt
