import Hyper.PiEFieldDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
First isolated step toward a genuinely computable `ℚ(X,Y)` fraction field.

The runtime carrier is the existing executable sparse-list normal form.  For
proofs only, `toGroupAlgebra` interprets it in Mathlib's group algebra
`ℚ[ℚ × ℚ]`, which is known to have no zero divisors.  The connection is
proved in `Hyper/PiEFieldDomain.lean` (injective on canonical forms, a ring
homomorphism), and `denote : Fraction → FractionRing ℚ[ℚ×ℚ]` is injective
and homomorphic, so `Field Fraction` below is a genuine Mathlib field: no
axioms, no `sorry`, while `+ * ⁻¹ =` stay executable (`native_decide`).

This experiment deliberately lives outside `PiEField.lean` and is not selected
as the active coefficient backend yet.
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

private theorem toGroupAlgebra_ne_zero {p : PolyNF} (hp : p ≠ 0) :
    toGroupAlgebra p ≠ 0 := by
  intro h
  apply hp
  apply toGroupAlgebra_injective
  simpa [toGroupAlgebra_zero] using h

/-- A raw fraction with a certified nonzero denominator. -/
structure FracRep where
  num : PolyNF
  den : PolyNF
  den_ne_zero : den ≠ 0

/-- Mathematical fraction equality by cross multiplication. -/
def FracRep.Equivalent (a b : FracRep) : Prop :=
  a.num * b.den = b.num * a.den

instance (a b : FracRep) : Decidable (a.Equivalent b) :=
  decEq (a.num * b.den) (b.num * a.den)

private theorem equivalent_refl (a : FracRep) : a.Equivalent a := rfl

private theorem equivalent_symm {a b : FracRep} (h : a.Equivalent b) :
    b.Equivalent a := h.symm

/-- This is the first place the no-zero-divisors certificate matters:
    cancellation of the middle denominator proves transitivity. -/
private theorem equivalent_trans {a b c : FracRep}
    (hab : a.Equivalent b) (hbc : b.Equivalent c) : a.Equivalent c := by
  have hab' := congrArg toGroupAlgebra hab
  have hbc' := congrArg toGroupAlgebra hbc
  rw [toGroupAlgebra_mul, toGroupAlgebra_mul] at hab' hbc'
  apply toGroupAlgebra_injective
  rw [toGroupAlgebra_mul, toGroupAlgebra_mul]
  apply mul_left_cancel₀ (toGroupAlgebra_ne_zero b.den_ne_zero)
  calc
    toGroupAlgebra b.den * (toGroupAlgebra a.num * toGroupAlgebra c.den) =
        (toGroupAlgebra a.num * toGroupAlgebra b.den) * toGroupAlgebra c.den := by ring
    _ = (toGroupAlgebra b.num * toGroupAlgebra a.den) * toGroupAlgebra c.den := by rw [hab']
    _ = toGroupAlgebra a.den * (toGroupAlgebra b.num * toGroupAlgebra c.den) := by ring
    _ = toGroupAlgebra a.den * (toGroupAlgebra c.num * toGroupAlgebra b.den) := by rw [hbc']
    _ = toGroupAlgebra b.den * (toGroupAlgebra c.num * toGroupAlgebra a.den) := by ring

instance fracSetoid : Setoid FracRep where
  r := FracRep.Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

instance (a b : FracRep) : Decidable (a ≈ b) :=
  decEq (a.num * b.den) (b.num * a.den)

/-- The quotient carrier on which ordinary Lean equality is fraction equality. -/
abbrev Fraction := Quotient fracSetoid

instance : DecidableEq Fraction := Quotient.decidableEq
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

private def repString (a : FracRep) : String :=
  if a.den.terms = [(1, 0, 0)] then polyString a.num
  else s!"({polyString a.num})/({polyString a.den})"

private unsafe def fractionStringImpl (x : Fraction) : String :=
  repString (Quot.unquot x)

/-- Display only: shows the stored representative (not gcd-reduced). -/
@[implemented_by fractionStringImpl] opaque fractionString : Fraction → String

instance : ToString Fraction := ⟨fractionString⟩
instance : Repr Fraction := ⟨fun x _ => fractionString x⟩

private theorem poly_one_ne_zero : (1 : PolyNF) ≠ 0 := fun h =>
  one_ne_zero (toGroupAlgebra_one.symm.trans ((congrArg toGroupAlgebra h).trans toGroupAlgebra_zero))

private def zeroRep : FracRep := ⟨0, 1, poly_one_ne_zero⟩
private def oneRep : FracRep := ⟨1, 1, poly_one_ne_zero⟩

private def addRep (a b : FracRep) : FracRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
    mul_ne_zero a.den_ne_zero b.den_ne_zero⟩

private def negRep (a : FracRep) : FracRep := ⟨-a.num, a.den, a.den_ne_zero⟩

private def mulRep (a b : FracRep) : FracRep :=
  ⟨a.num * b.num, a.den * b.den, mul_ne_zero a.den_ne_zero b.den_ne_zero⟩

private def invRep (a : FracRep) : FracRep :=
  if h : a.num = 0 then zeroRep else ⟨a.den, a.num, h⟩

/-! Semantics: a representative denotes `num/den` in Mathlib's fraction
field of `ℚ[ℚ×ℚ]`. Every operation is shown to commute with this, so
compatibility with `≈` and all field laws are theorems, not axioms. -/

abbrev ExactG := FractionRing GroupPoly

instance : CharZero ExactG := Algebra.charZero_of_charZero ℚ ExactG

noncomputable def embed (p : PolyNF) : ExactG := algebraMap GroupPoly ExactG (toGroupAlgebra p)

theorem embed_injective : Function.Injective embed :=
  (IsFractionRing.injective GroupPoly ExactG).comp toGroupAlgebra_injective

theorem embed_zero : embed 0 = 0 := by simp [embed, toGroupAlgebra_zero]
theorem embed_one : embed 1 = 1 := by simp [embed, toGroupAlgebra_one]
theorem embed_add (p q : PolyNF) : embed (p + q) = embed p + embed q := by
  simp [embed, toGroupAlgebra_add]
theorem embed_mul (p q : PolyNF) : embed (p * q) = embed p * embed q := by
  simp [embed, toGroupAlgebra_mul]
theorem embed_neg (p : PolyNF) : embed (-p) = -embed p := by simp [embed, toGroupAlgebra_neg]

theorem embed_ne_zero {p : PolyNF} (hp : p ≠ 0) : embed p ≠ 0 :=
  fun h => hp (embed_injective (h.trans embed_zero.symm))

noncomputable def value (a : FracRep) : ExactG := embed a.num / embed a.den

theorem value_eq_iff (a b : FracRep) : value a = value b ↔ a.Equivalent b := by
  unfold value FracRep.Equivalent
  rw [div_eq_div_iff (embed_ne_zero a.den_ne_zero) (embed_ne_zero b.den_ne_zero),
    ← embed_mul, ← embed_mul]
  exact embed_injective.eq_iff

theorem value_zero : value zeroRep = 0 := by simp [value, zeroRep, embed_zero]
theorem value_one : value oneRep = 1 := by simp [value, oneRep, embed_one]

theorem value_add (a b : FracRep) : value (addRep a b) = value a + value b := by
  have ha := embed_ne_zero a.den_ne_zero
  have hb := embed_ne_zero b.den_ne_zero
  simp only [value, addRep, embed_add, embed_mul]
  rw [div_add_div _ _ ha hb]; ring

theorem value_neg (a : FracRep) : value (negRep a) = -value a := by
  simp [value, negRep, embed_neg, neg_div]

theorem value_mul (a b : FracRep) : value (mulRep a b) = value a * value b := by
  simp [value, mulRep, embed_mul, mul_div_mul_comm]

theorem value_inv (a : FracRep) : value (invRep a) = (value a)⁻¹ := by
  unfold invRep
  split_ifs with h
  · rw [value_zero]; simp [value, h, embed_zero]
  · simp [value, inv_div]

theorem addRep_respects {a a' b b' : FracRep} (ha : a.Equivalent a') (hb : b.Equivalent b') :
    (addRep a b).Equivalent (addRep a' b') := by
  rw [← value_eq_iff] at *; rw [value_add, value_add, ha, hb]
theorem negRep_respects {a b : FracRep} (h : a.Equivalent b) :
    (negRep a).Equivalent (negRep b) := by
  rw [← value_eq_iff] at *; rw [value_neg, value_neg, h]
theorem mulRep_respects {a a' b b' : FracRep} (ha : a.Equivalent a') (hb : b.Equivalent b') :
    (mulRep a b).Equivalent (mulRep a' b') := by
  rw [← value_eq_iff] at *; rw [value_mul, value_mul, ha, hb]
theorem invRep_respects {a b : FracRep} (h : a.Equivalent b) :
    (invRep a).Equivalent (invRep b) := by
  rw [← value_eq_iff] at *; rw [value_inv, value_inv, h]

private def fracAdd (x y : Fraction) : Fraction :=
  Quotient.map₂ addRep (fun _ _ ha _ _ hb => addRep_respects ha hb) x y
private def fracNeg (x : Fraction) : Fraction :=
  Quotient.map negRep (fun _ _ h => negRep_respects h) x
private def fracMul (x y : Fraction) : Fraction :=
  Quotient.map₂ mulRep (fun _ _ ha _ _ hb => mulRep_respects ha hb) x y
private def fracInv (x : Fraction) : Fraction :=
  Quotient.map invRep (fun _ _ h => invRep_respects h) x

instance : Zero Fraction := ⟨Quotient.mk' zeroRep⟩
instance : One Fraction := ⟨Quotient.mk' oneRep⟩
instance : Add Fraction := ⟨fracAdd⟩
instance : Neg Fraction := ⟨fracNeg⟩
instance : Sub Fraction := ⟨fun x y => x + -y⟩
instance : Mul Fraction := ⟨fracMul⟩
instance : Inv Fraction := ⟨fracInv⟩
instance : Div Fraction := ⟨fun x y => x * y⁻¹⟩
instance : SMul ℕ Fraction := ⟨nsmulRec⟩
instance : SMul ℤ Fraction := ⟨zsmulRec⟩

/-- The denotation of a fraction; injective, so laws transfer from `ExactG`. -/
noncomputable def denote : Fraction → ExactG :=
  Quotient.lift value (fun a b h => (value_eq_iff a b).mpr h)

theorem denote_injective : Function.Injective denote := by
  intro x y
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact fun h => Quotient.sound ((value_eq_iff _ _).mp h)

theorem denote_zero : denote 0 = 0 := value_zero
theorem denote_one : denote 1 = 1 := value_one
theorem denote_add (x y : Fraction) : denote (x + y) = denote x + denote y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_add _ _
theorem denote_mul (x y : Fraction) : denote (x * y) = denote x * denote y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_mul _ _
theorem denote_neg (x : Fraction) : denote (-x) = -denote x := by
  induction x using Quotient.ind; exact value_neg _
theorem denote_inv (x : Fraction) : denote x⁻¹ = (denote x)⁻¹ := by
  induction x using Quotient.ind; exact value_inv _

/-- Prove an identity of `Fraction` by computing its denotation. -/
macro "denote_law" : tactic =>
  `(tactic| (intros; apply denote_injective; simp only [denote_add, denote_mul, denote_neg, denote_zero, denote_one]; ring))

def ofRat (q : ℚ) : Fraction :=
  Quotient.mk' (⟨normalize [(q, 0, 0)], 1, poly_one_ne_zero⟩ : FracRep)

theorem denote_ofRat (q : ℚ) : denote (ofRat q) = (q : ExactG) := by
  show embed (normalize [(q, 0, 0)]) / embed 1 = _
  rw [embed_one, div_one, embed, toGroupAlgebra_normalize]
  have : PiEField.toAlg [(q, 0, 0)] = algebraMap ℚ GroupPoly q := by
    simp [PiEField.toAlg, PiEField.key, AddMonoidAlgebra.coe_algebraMap]; rfl
  rw [this]
  exact eq_ratCast ((algebraMap GroupPoly ExactG).comp (algebraMap ℚ GroupPoly)) q

instance : CommRing Fraction where
  add_assoc := by denote_law
  zero_add := by denote_law
  add_zero := by denote_law
  add_comm := by denote_law
  neg_add_cancel := by denote_law
  mul_assoc := by denote_law
  one_mul := by denote_law
  mul_one := by denote_law
  left_distrib := by denote_law
  right_distrib := by denote_law
  zero_mul := by denote_law
  mul_zero := by denote_law
  mul_comm := by denote_law
  sub_eq_add_neg := by intros; rfl
  natCast n := ofRat n
  natCast_zero := denote_injective (by rw [denote_ofRat, denote_zero]; simp)
  natCast_succ n := by
    show ofRat ((n + 1 : ℕ) : ℚ) = ofRat (n : ℚ) + 1
    apply denote_injective
    rw [denote_add, denote_ofRat, denote_ofRat, denote_one]; push_cast; ring
  intCast z := ofRat z
  intCast_ofNat n := by
    show ofRat ((n : ℤ) : ℚ) = ofRat (n : ℚ)
    simp
  intCast_negSucc n := by
    show ofRat (Int.negSucc n : ℚ) = -ofRat ((n + 1 : ℕ) : ℚ)
    apply denote_injective
    rw [denote_neg, denote_ofRat, denote_ofRat, Int.cast_negSucc]; push_cast; ring
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

instance : Field Fraction where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (denote_zero.symm.trans
    ((congrArg denote h).trans denote_one))⟩
  inv_zero := denote_injective (by rw [denote_inv, denote_zero, inv_zero])
  mul_inv_cancel := fun x hx => denote_injective (by
    rw [denote_mul, denote_inv, denote_one, mul_inv_cancel₀]
    exact fun h => hx (denote_injective (h.trans denote_zero.symm)))
  ratCast q := ofRat q
  ratCast_def q := by
    apply denote_injective
    show denote (ofRat q) = denote (ofRat q.num * (ofRat q.den)⁻¹)
    rw [denote_mul, denote_inv, denote_ofRat, denote_ofRat, denote_ofRat, Rat.cast_def]
    push_cast; rw [div_eq_mul_inv]
  nnratCast q := ofRat q
  nnratCast_def q := by
    apply denote_injective
    show denote (ofRat q) = denote (ofRat q.num * (ofRat q.den)⁻¹)
    rw [denote_mul, denote_inv, denote_ofRat, denote_ofRat, denote_ofRat, Rat.cast_def,
      NNRat.num_coe, NNRat.den_coe]
    push_cast; rw [div_eq_mul_inv]
  nnqsmul := _
  nnqsmul_def := by intros; rfl
  qsmul := _
  qsmul_def := by intros; rfl


instance : Coe ℚ Fraction := ⟨ofRat⟩
instance : Coe ℤ Fraction := ⟨fun z => ofRat z⟩
instance : Coe ℕ Fraction := ⟨fun n => ofRat n⟩

def ofPoly (p : PiEField) : Fraction :=
  Quotient.mk' (⟨normalize p, 1, poly_one_ne_zero⟩ : FracRep)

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
