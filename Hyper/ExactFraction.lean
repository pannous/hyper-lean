
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Field.Basic

/-!
Executable fields of fractions, proved lawful.
==============================================

Input: a carrier `P` whose `0 1 + * -` are executable and canonical (ordinary
`=` is the intended equality), together with a *faithful semantics*
`sem : P → D` — an injective map respecting `0 1 + * -` into an integral
domain `D`.

Output: `Frac S`, a quotient of `num/den` pairs with
• executable `+ - * ⁻¹` and decidable `=` (cross-multiplication in `P`), and
• a genuine Mathlib `Field` instance: `denote : Frac S → FractionRing D` is
  injective and homomorphic, so every law is pulled back from Mathlib.

Optionally, `OrderedSemantics` adds an executable sign on `P` certified
against an ordered field `K`; then `Frac S` gets a decidable linear order
making it a strict ordered field.

Used twice: `ℚ(π,e)` (`Hyper/ComputableFractionAttempt.lean`) and the field of
fractions of `R*` (`Hyper/HyperFraction.lean`).
-/

set_option linter.unusedSectionVars false

namespace ExactFraction

/-- A faithful ring semantics for an executable carrier. -/
structure Semantics (P D : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P]
    [CommRing D] [Algebra ℚ D] where
  sem : P → D
  injective : Function.Injective sem
  map_zero : sem 0 = 0
  map_one : sem 1 = 1
  map_add : ∀ p q, sem (p + q) = sem p + sem q
  map_mul : ∀ p q, sem (p * q) = sem p * sem q
  map_neg : ∀ p, sem (-p) = -sem p
  /-- Executable embedding of the rationals. -/
  ofRat : ℚ → P
  map_ofRat : ∀ q, sem (ofRat q) = algebraMap ℚ D q

variable {P D : Type} [Zero P] [One P] [Add P] [Mul P] [Neg P] [DecidableEq P]
  [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D)

namespace Semantics

include S in
theorem ne_zero_iff {p : P} : S.sem p ≠ 0 ↔ p ≠ 0 :=
  ⟨fun h hp => h (hp ▸ S.map_zero), fun hp h => hp (S.injective (h.trans S.map_zero.symm))⟩

include S in
theorem one_ne_zero : (1 : P) ≠ 0 :=
  (Semantics.ne_zero_iff S).mp (by rw [S.map_one]; exact _root_.one_ne_zero)

include S in
theorem mul_ne_zero {p q : P} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  (ne_zero_iff S).mp (by
    rw [S.map_mul]; exact _root_.mul_ne_zero ((ne_zero_iff S).mpr hp) ((ne_zero_iff S).mpr hq))

end Semantics

/-- A representative `num/den` with nonzero denominator. -/
structure Rep (P : Type) [Zero P] where
  num : P
  den : P
  den_ne_zero : den ≠ 0

/-- Cross-multiplication; decidable because `P` has decidable `=`. -/
def Rep.Equivalent (a b : Rep P) : Prop := a.num * b.den = b.num * a.den

instance (a b : Rep P) : Decidable (a.Equivalent b) := decEq _ _

/-- The fraction field of `D`, where `Frac S` is interpreted. -/
abbrev Exact (D : Type) [CommRing D] [IsDomain D] := FractionRing D

instance : CharZero (Exact D) := Algebra.charZero_of_charZero ℚ (Exact D)

noncomputable def embed (p : P) : Exact D := algebraMap D (Exact D) (S.sem p)

theorem embed_injective : Function.Injective (embed S) :=
  (IsFractionRing.injective D (Exact D)).comp S.injective

theorem embed_ne_zero {p : P} (hp : p ≠ 0) : embed S p ≠ 0 :=
  fun h => hp (embed_injective S (h.trans (by simp [embed, S.map_zero])))

/-- The value `num/den` of a representative. -/
noncomputable def value (a : Rep P) : Exact D := embed S a.num / embed S a.den

theorem value_eq_iff (a b : Rep P) : value S a = value S b ↔ a.Equivalent b := by
  unfold value Rep.Equivalent
  rw [div_eq_div_iff (embed_ne_zero S a.den_ne_zero) (embed_ne_zero S b.den_ne_zero)]
  simp only [embed, ← map_mul, ← S.map_mul]
  exact (embed_injective S).eq_iff

def setoid : Setoid (Rep P) where
  r := Rep.Equivalent
  iseqv := ⟨fun a => (value_eq_iff S a a).mp rfl,
    fun h => (value_eq_iff S _ _).mp ((value_eq_iff S _ _).mpr h).symm,
    fun h₁ h₂ => (value_eq_iff S _ _).mp
      (((value_eq_iff S _ _).mpr h₁).trans ((value_eq_iff S _ _).mpr h₂))⟩

/-- The executable field of fractions. -/
def Frac := Quotient (setoid S)

instance : DecidableEq (Frac S) :=
  @Quotient.decidableEq _ (setoid S) (fun a b => (inferInstance : Decidable (a.Equivalent b)))

def repAdd (a b : Rep P) : Rep P :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
    Semantics.mul_ne_zero S a.den_ne_zero b.den_ne_zero⟩
def repMul (a b : Rep P) : Rep P :=
  ⟨a.num * b.num, a.den * b.den, Semantics.mul_ne_zero S a.den_ne_zero b.den_ne_zero⟩
def repNeg (a : Rep P) : Rep P := ⟨-a.num, a.den, a.den_ne_zero⟩
def repOfP (p : P) : Rep P := ⟨p, 1, Semantics.one_ne_zero S⟩
def repInv (a : Rep P) : Rep P :=
  if h : a.num = 0 then repOfP S 0 else ⟨a.den, a.num, h⟩

theorem value_ofP (p : P) : value S (repOfP S p) = embed S p := by
  simp [value, repOfP, embed, S.map_one]

theorem value_add (a b : Rep P) : value S (repAdd S a b) = value S a + value S b := by
  have ha := embed_ne_zero S a.den_ne_zero
  have hb := embed_ne_zero S b.den_ne_zero
  simp only [value, repAdd, embed, S.map_add, S.map_mul, map_add, map_mul] at ha hb ⊢
  rw [div_add_div _ _ ha hb]; ring

theorem value_mul (a b : Rep P) : value S (repMul S a b) = value S a * value S b := by
  simp only [value, repMul, embed, S.map_mul, map_mul]; rw [mul_div_mul_comm]

theorem value_neg (a : Rep P) : value S (repNeg a) = -value S a := by
  simp [value, repNeg, embed, S.map_neg, neg_div]

theorem value_inv (a : Rep P) : value S (repInv S a) = (value S a)⁻¹ := by
  unfold repInv
  split_ifs with h
  · rw [value_ofP]; simp [value, h, embed, S.map_zero]
  · simp [value, inv_div]

private theorem respects₂ {f : Rep P → Rep P → Rep P} {g : Exact D → Exact D → Exact D}
    (hf : ∀ a b, value S (f a b) = g (value S a) (value S b))
    {a a' b b' : Rep P} (ha : a.Equivalent a') (hb : b.Equivalent b') :
    (f a b).Equivalent (f a' b') := by
  rw [← value_eq_iff S] at *; rw [hf, hf, ha, hb]

private theorem respects₁ {f : Rep P → Rep P} {g : Exact D → Exact D}
    (hf : ∀ a, value S (f a) = g (value S a)) {a b : Rep P} (h : a.Equivalent b) :
    (f a).Equivalent (f b) := by
  rw [← value_eq_iff S] at *; rw [hf, hf, h]

/-- Embed a carrier value as a fraction `p/1`. -/
def ofP (p : P) : Frac S := Quotient.mk (setoid S) (repOfP S p)

instance : Zero (Frac S) := ⟨ofP S 0⟩
instance : One (Frac S) := ⟨ofP S 1⟩
instance : Add (Frac S) :=
  ⟨Quotient.map₂ (sa := setoid S) (sb := setoid S) (sc := setoid S) (repAdd S)
    (fun _ _ ha _ _ hb => respects₂ S (value_add S) ha hb)⟩
instance : Mul (Frac S) :=
  ⟨Quotient.map₂ (sa := setoid S) (sb := setoid S) (sc := setoid S) (repMul S)
    (fun _ _ ha _ _ hb => respects₂ S (value_mul S) ha hb)⟩
instance : Neg (Frac S) :=
  ⟨Quotient.map (sa := setoid S) (sb := setoid S) repNeg (fun _ _ h => respects₁ S (value_neg S) h)⟩
instance : Inv (Frac S) :=
  ⟨Quotient.map (sa := setoid S) (sb := setoid S) (repInv S) (fun _ _ h => respects₁ S (value_inv S) h)⟩
instance : Sub (Frac S) := ⟨fun x y => x + -y⟩
instance : Div (Frac S) := ⟨fun x y => x * y⁻¹⟩
instance : SMul ℕ (Frac S) := ⟨nsmulRec⟩
instance : SMul ℤ (Frac S) := ⟨zsmulRec⟩

/-- Executable rational embedding. -/
def ofRat (q : ℚ) : Frac S := ofP S (S.ofRat q)

variable {S}

/-- The denotation; injective and homomorphic, so laws transfer from `Exact D`. -/
noncomputable def denote : Frac S → Exact D :=
  Quotient.lift (s := setoid S) (value S) (fun a b h => (value_eq_iff S a b).mpr h)

theorem denote_mk (a : Rep P) : denote (Quotient.mk (setoid S) a) = value S a := rfl

theorem denote_injective : Function.Injective (denote (S := S)) := by
  intro x y
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact fun h => Quotient.sound ((value_eq_iff S _ _).mp h)

theorem denote_ofP (p : P) : denote (ofP S p) = embed S p := value_ofP S p
theorem denote_zero : denote (0 : Frac S) = 0 := by
  show denote (ofP S 0) = 0; rw [denote_ofP]; simp [embed, S.map_zero]
theorem denote_one : denote (1 : Frac S) = 1 := by
  show denote (ofP S 1) = 1; rw [denote_ofP]; simp [embed, S.map_one]
theorem denote_add (x y : Frac S) : denote (x + y) = denote x + denote y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_add S _ _
theorem denote_mul (x y : Frac S) : denote (x * y) = denote x * denote y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_mul S _ _
theorem denote_neg (x : Frac S) : denote (-x) = -denote x := by
  induction x using Quotient.ind; exact value_neg S _
theorem denote_inv (x : Frac S) : denote x⁻¹ = (denote x)⁻¹ := by
  induction x using Quotient.ind; exact value_inv S _
theorem denote_ofRat (q : ℚ) : denote (ofRat S q) = algebraMap ℚ (Exact D) q := by
  rw [ofRat, denote_ofP, embed, S.map_ofRat]; exact (IsScalarTower.algebraMap_apply ℚ D _ q).symm

/-- Prove an identity of `Frac S` by computing its denotation. -/
macro "denote_law" : tactic =>
  `(tactic| (intros; apply denote_injective; simp only [denote_add, denote_mul, denote_neg, denote_zero, denote_one]; ring))

private theorem denote_ofRat_cast (q : ℚ) : denote (ofRat S q) = (q : Exact D) := by
  rw [denote_ofRat]; exact eq_ratCast (algebraMap ℚ (Exact D)) q

instance : CommRing (Frac S) where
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
  natCast n := ofRat S n
  natCast_zero := denote_injective (by rw [denote_ofRat_cast, denote_zero]; simp)
  natCast_succ n := by
    show ofRat S ((n + 1 : ℕ) : ℚ) = ofRat S (n : ℚ) + 1
    apply denote_injective
    rw [denote_add, denote_ofRat_cast, denote_ofRat_cast, denote_one]; push_cast; ring
  intCast z := ofRat S z
  intCast_ofNat n := by show ofRat S ((n : ℤ) : ℚ) = ofRat S (n : ℚ); simp
  intCast_negSucc n := by
    show ofRat S (Int.negSucc n : ℚ) = -ofRat S ((n + 1 : ℕ) : ℚ)
    apply denote_injective
    rw [denote_neg, denote_ofRat_cast, denote_ofRat_cast, Int.cast_negSucc]; push_cast; ring
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

private theorem one_ne_zero' : (1 : Frac S) ≠ 0 := fun h =>
  _root_.one_ne_zero (denote_one.symm.trans ((congrArg denote h).trans denote_zero))

instance : Field (Frac S) where
  exists_pair_ne := ⟨0, 1, fun h => one_ne_zero' h.symm⟩
  inv_zero := denote_injective (by rw [denote_inv, denote_zero, inv_zero])
  mul_inv_cancel x hx := denote_injective (by
    rw [denote_mul, denote_inv, denote_one, mul_inv_cancel₀]
    exact fun h => hx (denote_injective (h.trans denote_zero.symm)))
  ratCast q := ofRat S q
  ratCast_def q := by
    apply denote_injective
    show denote (ofRat S q) = denote (ofRat S q.num * (ofRat S q.den)⁻¹)
    rw [denote_mul, denote_inv, denote_ofRat_cast, denote_ofRat_cast, denote_ofRat_cast,
      Rat.cast_def]
    push_cast; rw [div_eq_mul_inv]
  nnratCast q := ofRat S q
  nnratCast_def q := by
    apply denote_injective
    show denote (ofRat S q) = denote (ofRat S q.num * (ofRat S q.den)⁻¹)
    rw [denote_mul, denote_inv, denote_ofRat_cast, denote_ofRat_cast, denote_ofRat_cast,
      Rat.cast_def, NNRat.num_coe, NNRat.den_coe]
    push_cast; rw [div_eq_mul_inv]
  nnqsmul := _
  nnqsmul_def := by intros; rfl
  qsmul := _
  qsmul_def := by intros; rfl

theorem ofP_add (p q : P) : ofP S (p + q) = ofP S p + ofP S q :=
  denote_injective (by rw [denote_add, denote_ofP, denote_ofP, denote_ofP]; simp [embed, S.map_add])
theorem ofP_mul (p q : P) : ofP S (p * q) = ofP S p * ofP S q :=
  denote_injective (by rw [denote_mul, denote_ofP, denote_ofP, denote_ofP]; simp [embed, S.map_mul])
theorem ofP_injective : Function.Injective (ofP S) := fun p q h =>
  embed_injective S (by rw [← denote_ofP, ← denote_ofP, h])

/-! ### Display -/

private unsafe def stringImpl (show' : P → String) (x : Frac S) : String :=
  let a : Rep P := Quot.unquot x
  if a.den = 1 then show' a.num else s!"({show' a.num})/({show' a.den})"

/-- Display only: shows the stored representative (not reduced). -/
@[implemented_by stringImpl] opaque toStringWith (show' : P → String) : Frac S → String

/-! ### Order from a certified sign -/

/-- An executable sign on `P`, certified against an ordered field `K`. -/
structure OrderedSemantics (S : Semantics P D) (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] where
  toK : D →+* K
  injective : Function.Injective toK
  sign : P → Ordering
  sign_correct : ∀ p, sign p = compare (toK (S.sem p)) 0

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K)

/-- The real reading of a fraction. -/
noncomputable def reading : Frac S →+* K :=
  ((IsFractionRing.lift (A := D) (K := Exact D) O.injective : Exact D →+* K)).comp
    { toFun := denote, map_one' := denote_one, map_mul' := denote_mul,
      map_zero' := denote_zero, map_add' := denote_add }

theorem reading_injective : Function.Injective (reading O) := (reading O).injective

theorem reading_ofP (p : P) : reading O (ofP S p) = O.toK (S.sem p) := by
  simp [reading, denote_ofP, embed]

def repSign (a : Rep P) : Ordering :=
  match O.sign a.num, O.sign a.den with
  | .eq, _ => .eq
  | .gt, .gt | .lt, .lt => .gt
  | _, _ => .lt

private theorem compare_div (x y : K) (hy : y ≠ 0) :
    compare (x / y) 0 =
      match compare x 0, compare y 0 with
      | .eq, _ => .eq
      | .gt, .gt | .lt, .lt => .gt
      | _, _ => .lt := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
  rcases lt_trichotomy y 0 with hy' | hy' | hy' <;>
  simp_all [compare_lt_iff_lt.mpr, compare_gt_iff_gt.mpr, div_neg_of_neg_of_pos,
    div_neg_of_pos_of_neg, div_pos_of_neg_of_neg]

theorem repSign_eq (a : Rep P) :
    repSign O a = compare (reading O (Quotient.mk (setoid S) a)) 0 := by
  have hnum : reading O (Quotient.mk (setoid S) a) =
      O.toK (S.sem a.num) / O.toK (S.sem a.den) := by
    show IsFractionRing.lift O.injective (denote (Quotient.mk (setoid S) a)) = _
    rw [denote_mk, value, embed, embed, map_div₀, IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap]
  have hden : O.toK (S.sem a.den) ≠ 0 :=
    (map_ne_zero_iff _ O.injective).mpr ((Semantics.ne_zero_iff S).mpr a.den_ne_zero)
  rw [hnum, compare_div _ _ hden, ← O.sign_correct, ← O.sign_correct]; rfl

/-- Executable sign of a fraction. -/
def sign : Frac S → Ordering :=
  Quotient.lift (s := setoid S) (repSign O) (fun a b h => by
    rw [repSign_eq, repSign_eq, Quotient.sound h])

theorem sign_eq (x : Frac S) : sign O x = compare (reading O x) 0 := by
  induction x using Quotient.ind; exact repSign_eq O _

theorem lt_iff_sign (a b : Frac S) : reading O a < reading O b ↔ sign O (a - b) = .lt := by
  rw [sign_eq, map_sub, compare_lt_iff_lt, sub_neg]

theorem le_iff_sign (a b : Frac S) : reading O a ≤ reading O b ↔ sign O (a - b) ≠ .gt := by
  rw [sign_eq, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]

/-- The order pulled back along `reading`, decided by the executable `sign`. -/
def linearOrder : LinearOrder (Frac S) where
  le a b := reading O a ≤ reading O b
  lt a b := reading O a < reading O b
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := reading_injective O (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := decidable_of_iff _ (le_iff_sign O a b).symm
  toDecidableLT a b := decidable_of_iff _ (lt_iff_sign O a b).symm
  toDecidableEq := inferInstance

theorem isStrictOrderedRing :
    letI := linearOrder O; IsStrictOrderedRing (Frac S) := by
  letI := linearOrder O
  have : IsOrderedAddMonoid (Frac S) :=
    ⟨fun a b h c => by
      show reading O (a + c) ≤ reading O (b + c)
      rw [map_add, map_add]; exact add_le_add_left (show reading O a ≤ reading O b from h) _,
     fun a b h c => by
      show reading O (c + a) ≤ reading O (c + b)
      rw [map_add, map_add]; exact add_le_add_right (show reading O a ≤ reading O b from h) _⟩
  have : ZeroLEOneClass (Frac S) :=
    ⟨show reading O 0 ≤ reading O 1 by rw [map_zero, map_one]; exact zero_le_one⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    show reading O 0 < reading O (a * b)
    have ha' : reading O 0 < reading O a := ha
    have hb' : reading O 0 < reading O b := hb
    rw [map_zero] at *; rw [map_mul]; exact mul_pos ha' hb'

end ExactFraction
