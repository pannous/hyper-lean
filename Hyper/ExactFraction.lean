
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Field.Basic

/-!
Executable fields of fractions, proved lawful.
==============================================

Input: a carrier `P` whose `0 1 + * - ℚ-cast` are executable and canonical
(ordinary `=` is the intended equality), together with a *faithful semantics*
`sem : P → D` — an injective map respecting `0 1 + * - ℚ-cast` into an
integral domain `D`.

Output: `Frac P`, a quotient of `num/den` pairs with
• executable `+ - * ⁻¹` and decidable `=` (cross-multiplication in `P`), and
• a genuine Mathlib `Field` instance: `denote S : Frac P → FractionRing D` is
  injective and homomorphic, so every law is pulled back from Mathlib.

The semantics is noncomputable (`D` is typically a Mathlib `Finsupp` algebra),
so it must never become runtime data: the executable part depends on `P`
alone, and the semantics enters only through the `Prop` `Faithful P`, which
proofs unpack with `Faithful.elim`. Why this is sound and what is trusted:
`notes/computable-vs-noncomputable.md`.

Optionally, an executable `sign : P → Ordering` certified against an ordered
field `K` (`OrderFaithful P sign`) gives `Frac P` a decidable linear order
making it a strict ordered field.

Used for the field of fractions of `R*` (`Hyper/HyperFraction.lean`).
-/

set_option linter.unusedSectionVars false

namespace ExactFraction

/-- A faithful ring semantics for an executable carrier. -/
structure Semantics (P D : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P]
    [CommRing D] [Algebra ℚ D] where
  sem : P → D
  injective : Function.Injective sem
  map_zero : sem 0 = 0
  map_one : sem 1 = 1
  map_add : ∀ p q, sem (p + q) = sem p + sem q
  map_mul : ∀ p q, sem (p * q) = sem p * sem q
  map_neg : ∀ p, sem (-p) = -sem p
  map_ratCast : ∀ q : ℚ, sem (q : P) = algebraMap ℚ D q

variable {P : Type} [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P]

/-- Some faithful semantics into a domain exists. A `Prop`: erased at runtime. -/
class Faithful (P : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P] : Prop where
  out : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ℚ D), Nonempty (Semantics P D)

theorem Faithful.of {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D) :
    Faithful P := ⟨⟨D, _, inferInstance, _, ⟨S⟩⟩⟩

theorem Faithful.elim [h : Faithful P] {p : Prop}
    (k : ∀ {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D], Semantics P D → p) : p := by
  obtain ⟨D, _, _, _, ⟨S⟩⟩ := h.out; exact k S

namespace Semantics
variable {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D)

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

instance [DecidableEq P] (a b : Rep P) : Decidable (a.Equivalent b) := decEq _ _

/-- The fraction field of `D`, where `Frac P` is interpreted. -/
abbrev Exact (D : Type) [CommRing D] [IsDomain D] := FractionRing D

/-! ### Semantics of representatives (proof-only) -/

section Value
variable {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D)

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

end Value

/-! ### The executable field of fractions -/

variable [Faithful P] [inst_decEq : DecidableEq P]

def setoid (P : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P] [Faithful P] :
    Setoid (Rep P) where
  r := Rep.Equivalent
  iseqv := Faithful.elim (P := P) fun S =>
    ⟨fun a => (value_eq_iff S a a).mp rfl,
      fun h => (value_eq_iff S _ _).mp ((value_eq_iff S _ _).mpr h).symm,
      fun h₁ h₂ => (value_eq_iff S _ _).mp
        (((value_eq_iff S _ _).mpr h₁).trans ((value_eq_iff S _ _).mpr h₂))⟩

/-- The executable field of fractions. -/
def Frac (P : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P] [Faithful P] :=
  Quotient (setoid P)

instance : DecidableEq (Frac P) :=
  @Quotient.decidableEq _ (setoid P) (fun a b => (inferInstance : Decidable (a.Equivalent b)))

theorem one_ne_zero' : (1 : P) ≠ 0 := Faithful.elim (P := P) fun S => S.one_ne_zero
theorem mul_ne_zero' {p q : P} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  Faithful.elim (P := P) fun S => S.mul_ne_zero hp hq

def repAdd (a b : Rep P) : Rep P :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, mul_ne_zero' a.den_ne_zero b.den_ne_zero⟩
def repMul (a b : Rep P) : Rep P :=
  ⟨a.num * b.num, a.den * b.den, mul_ne_zero' a.den_ne_zero b.den_ne_zero⟩
def repNeg (a : Rep P) : Rep P := ⟨-a.num, a.den, a.den_ne_zero⟩
def repOfP (p : P) : Rep P := ⟨p, 1, one_ne_zero'⟩
def repInv (a : Rep P) : Rep P :=
  if h : a.num = 0 then repOfP 0 else ⟨a.den, a.num, h⟩

section ValueOps
variable {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D)

theorem value_ofP (p : P) : value S (repOfP p) = embed S p := by
  simp [value, repOfP, embed, S.map_one]

theorem value_add (a b : Rep P) : value S (repAdd a b) = value S a + value S b := by
  have ha := embed_ne_zero S a.den_ne_zero
  have hb := embed_ne_zero S b.den_ne_zero
  simp only [value, repAdd, embed, S.map_add, S.map_mul, map_add, map_mul] at ha hb ⊢
  rw [div_add_div _ _ ha hb]; ring

theorem value_mul (a b : Rep P) : value S (repMul a b) = value S a * value S b := by
  simp only [value, repMul, embed, S.map_mul, map_mul]; rw [mul_div_mul_comm]

theorem value_neg (a : Rep P) : value S (repNeg a) = -value S a := by
  simp [value, repNeg, embed, S.map_neg, neg_div]

theorem value_inv (a : Rep P) : value S (repInv a) = (value S a)⁻¹ := by
  unfold repInv
  split_ifs with h
  · rw [value_ofP]; simp [value, h, embed, S.map_zero]
  · simp [value, inv_div]

end ValueOps

private theorem respects₂ {f : Rep P → Rep P → Rep P}
    (hf : ∀ {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D),
      ∃ g : Exact D → Exact D → Exact D, ∀ a b, value S (f a b) = g (value S a) (value S b))
    {a a' b b' : Rep P} (ha : a.Equivalent a') (hb : b.Equivalent b') :
    (f a b).Equivalent (f a' b') := Faithful.elim (P := P) fun S => by
  obtain ⟨g, hg⟩ := hf S
  rw [← value_eq_iff S] at *; rw [hg, hg, ha, hb]

private theorem respects₁ {f : Rep P → Rep P}
    (hf : ∀ {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D),
      ∃ g : Exact D → Exact D, ∀ a, value S (f a) = g (value S a))
    {a b : Rep P} (h : a.Equivalent b) : (f a).Equivalent (f b) := Faithful.elim (P := P) fun S => by
  obtain ⟨g, hg⟩ := hf S
  rw [← value_eq_iff S] at *; rw [hg, hg, h]

/-- Embed a carrier value as a fraction `p/1`. -/
def ofP (p : P) : Frac P := Quotient.mk (setoid P) (repOfP p)

instance : Zero (Frac P) := ⟨ofP 0⟩
instance : One (Frac P) := ⟨ofP 1⟩
instance : Add (Frac P) :=
  ⟨Quotient.map₂ (sa := setoid P) (sb := setoid P) (sc := setoid P) repAdd
    (fun _ _ ha _ _ hb => respects₂ (fun S => ⟨_, value_add S⟩) ha hb)⟩
instance : Mul (Frac P) :=
  ⟨Quotient.map₂ (sa := setoid P) (sb := setoid P) (sc := setoid P) repMul
    (fun _ _ ha _ _ hb => respects₂ (fun S => ⟨_, value_mul S⟩) ha hb)⟩
instance : Neg (Frac P) :=
  ⟨Quotient.map (sa := setoid P) (sb := setoid P) repNeg
    (fun _ _ h => respects₁ (fun S => ⟨_, value_neg S⟩) h)⟩
instance : Inv (Frac P) :=
  ⟨Quotient.map (sa := setoid P) (sb := setoid P) repInv
    (fun _ _ h => respects₁ (fun S => ⟨_, value_inv S⟩) h)⟩
instance : Sub (Frac P) := ⟨fun x y => x + -y⟩
instance : Div (Frac P) := ⟨fun x y => x * y⁻¹⟩

/-- Executable rational embedding. -/
def ofRat (q : ℚ) : Frac P := ofP (q : P)

/-! ### Denotation and the field laws -/

section Denote
variable {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] (S : Semantics P D)

/-- The denotation; injective and homomorphic, so laws transfer from `Exact D`. -/
noncomputable def denote : Frac P → Exact D :=
  Quotient.lift (s := setoid P) (value S) (fun a b h => (value_eq_iff S a b).mpr h)

theorem denote_mk (a : Rep P) : denote S (Quotient.mk (setoid P) a) = value S a := rfl

theorem denote_injective : Function.Injective (denote S) := by
  intro x y
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact fun h => Quotient.sound ((value_eq_iff S _ _).mp h)

theorem denote_ofP (p : P) : denote S (ofP p) = embed S p := value_ofP S p
theorem denote_zero : denote S (0 : Frac P) = 0 := by
  show denote S (ofP 0) = 0; rw [denote_ofP]; simp [embed, S.map_zero]
theorem denote_one : denote S (1 : Frac P) = 1 := by
  show denote S (ofP 1) = 1; rw [denote_ofP]; simp [embed, S.map_one]
theorem denote_add (x y : Frac P) : denote S (x + y) = denote S x + denote S y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_add S _ _
theorem denote_mul (x y : Frac P) : denote S (x * y) = denote S x * denote S y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact value_mul S _ _
theorem denote_neg (x : Frac P) : denote S (-x) = -denote S x := by
  induction x using Quotient.ind; exact value_neg S _
theorem denote_inv (x : Frac P) : denote S x⁻¹ = (denote S x)⁻¹ := by
  induction x using Quotient.ind; exact value_inv S _
theorem denote_ofRat (q : ℚ) : denote S (ofRat q : Frac P) = (q : Exact D) := by
  rw [ofRat, denote_ofP, embed, S.map_ratCast, ← IsScalarTower.algebraMap_apply]
  exact eq_ratCast (algebraMap ℚ (Exact D)) q

end Denote

/-- Prove an identity of `Frac P` by computing its denotation under some semantics. -/
macro "denote_law " carrier:ident : tactic => `(tactic| (
  intros
  refine Faithful.elim (P := $carrier) (fun S => ?_)
  apply denote_injective S
  simp only [denote_add, denote_mul, denote_neg, denote_zero, denote_one]
  ring))

/-- Prove `ofRat`-cast identities by denotation. -/
macro "denote_cast " carrier:ident : tactic => `(tactic| (
  refine Faithful.elim (P := $carrier) (fun S => ?_)
  apply denote_injective S
  simp only [denote_add, denote_mul, denote_neg, denote_inv, denote_zero, denote_one, denote_ofRat]
  push_cast
  ring))

instance : CommRing (Frac P) where
  add_assoc := by denote_law P
  zero_add := by denote_law P
  add_zero := by denote_law P
  add_comm := by denote_law P
  neg_add_cancel := by denote_law P
  mul_assoc := by denote_law P
  one_mul := by denote_law P
  mul_one := by denote_law P
  left_distrib := by denote_law P
  right_distrib := by denote_law P
  zero_mul := by denote_law P
  mul_zero := by denote_law P
  mul_comm := by denote_law P
  sub_eq_add_neg := by intros; rfl
  natCast n := ofRat n
  natCast_zero := by show (ofRat ((0 : ℕ) : ℚ) : Frac P) = 0; denote_cast P
  natCast_succ n := by show (ofRat ((n + 1 : ℕ) : ℚ) : Frac P) = ofRat (n : ℚ) + 1; denote_cast P
  intCast z := ofRat z
  intCast_ofNat n := by show (ofRat ((n : ℤ) : ℚ) : Frac P) = ofRat (n : ℚ); simp
  intCast_negSucc n := by
    show (ofRat (Int.negSucc n : ℚ) : Frac P) = -ofRat ((n + 1 : ℕ) : ℚ)
    rw [Int.cast_negSucc]; denote_cast P
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

instance : Field (Frac P) where
  exists_pair_ne := ⟨0, 1, fun h => Faithful.elim (P := P) fun S =>
    _root_.one_ne_zero ((denote_one S).symm.trans ((congrArg (denote S) h).symm.trans
      (denote_zero S)))⟩
  inv_zero := Faithful.elim (P := P) fun S =>
    denote_injective S (by rw [denote_inv, denote_zero, inv_zero])
  mul_inv_cancel x hx := Faithful.elim (P := P) fun S => denote_injective S (by
    rw [denote_mul, denote_inv, denote_one, mul_inv_cancel₀]
    exact fun h => hx (denote_injective S (h.trans (denote_zero S).symm)))
  ratCast q := ofRat q
  ratCast_def q := by
    show (ofRat q : Frac P) = ofRat (q.num : ℚ) * (ofRat (q.den : ℚ))⁻¹
    refine Faithful.elim (P := P) fun S => ?_
    apply denote_injective S
    rw [denote_mul, denote_inv, denote_ofRat, denote_ofRat, denote_ofRat, Rat.cast_def]
    push_cast; rw [div_eq_mul_inv]
  nnratCast q := ofRat q
  nnratCast_def q := by
    show (ofRat q : Frac P) = ofRat (q.num : ℚ) * (ofRat (q.den : ℚ))⁻¹
    refine Faithful.elim (P := P) fun S => ?_
    apply denote_injective S
    rw [denote_mul, denote_inv, denote_ofRat, denote_ofRat, denote_ofRat, Rat.cast_def,
      NNRat.num_coe, NNRat.den_coe]
    push_cast; rw [div_eq_mul_inv]
  nnqsmul := _
  nnqsmul_def := by intros; rfl
  qsmul := _
  qsmul_def := by intros; rfl

theorem ofP_add (p q : P) : (ofP (p + q) : Frac P) = ofP p + ofP q := Faithful.elim (P := P)
  fun S => denote_injective S (by
    rw [denote_add, denote_ofP, denote_ofP, denote_ofP]; simp [embed, S.map_add])
theorem ofP_mul (p q : P) : (ofP (p * q) : Frac P) = ofP p * ofP q := Faithful.elim (P := P)
  fun S => denote_injective S (by
    rw [denote_mul, denote_ofP, denote_ofP, denote_ofP]; simp [embed, S.map_mul])
theorem ofP_injective : Function.Injective (ofP : P → Frac P) := fun p q h =>
  Faithful.elim (P := P) fun S =>
    embed_injective S (by rw [← denote_ofP S, ← denote_ofP S, h])

/-! ### Display -/

omit inst_decEq in
private unsafe def stringImpl [DecidableEq P] (show' : P → String)
    (divideByConstant : P → P → Option P) (x : Frac P) : String :=
  let a : Rep P := Quot.unquot x
  if a.den = 1 then show' a.num else
  match divideByConstant a.num a.den with
  | some q => show' q
  | none => s!"({show' a.num})/({show' a.den})"

omit inst_decEq in
/-- Display only: shows the stored representative (not gcd-reduced). `divideByConstant num den`
returns `num/den` in `P` when `den` is a constant, so `1/2` displays as `1/2`, not `(1)/(2)`. -/
@[implemented_by stringImpl] opaque toStringWith [DecidableEq P] (show' : P → String)
  (divideByConstant : P → P → Option P) : Frac P → String

/-! ### Order from a certified sign -/

/-- `sign` is the sign of the semantics read in an ordered field `K`. -/
structure OrderedSemantics {D : Type} [CommRing D] [Algebra ℚ D] (S : Semantics P D)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (sign : P → Ordering) where
  toK : D →+* K
  injective : Function.Injective toK
  sign_correct : ∀ p, sign p = compare (toK (S.sem p)) 0

/-- Some certification of `sign` exists. A `Prop`: erased at runtime. -/
class OrderFaithful (P : Type) [Zero P] [One P] [Add P] [Mul P] [Neg P] [RatCast P]
    (sign : P → Ordering) : Prop where
  out : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ℚ D) (S : Semantics P D)
    (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
    Nonempty (OrderedSemantics S K sign)

section Order
variable (sign : P → Ordering)

theorem OrderFaithful.of {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] {S : Semantics P D}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K sign) :
    OrderFaithful P sign := ⟨⟨D, _, inferInstance, _, S, K, _, _, inferInstance, ⟨O⟩⟩⟩

theorem OrderFaithful.elim [h : OrderFaithful P sign] {p : Prop}
    (k : ∀ {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D]
      {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (S : Semantics P D),
      OrderedSemantics S K sign → p) : p := by
  obtain ⟨D, _, _, _, S, K, _, _, _, ⟨O⟩⟩ := h.out; exact k S O

def repSign (a : Rep P) : Ordering :=
  match sign a.num, sign a.den with
  | .eq, _ => .eq
  | .gt, .gt | .lt, .lt => .gt
  | _, _ => .lt

section Reading
variable {sign} {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] {S : Semantics P D}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K sign)

/-- The reading of a fraction in `K`. -/
noncomputable def reading : Frac P →+* K :=
  ((IsFractionRing.lift (A := D) (K := Exact D) O.injective : Exact D →+* K)).comp
    { toFun := denote S, map_one' := denote_one S, map_mul' := denote_mul S,
      map_zero' := denote_zero S, map_add' := denote_add S }

theorem reading_injective : Function.Injective (reading O) := (reading O).injective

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
    repSign sign a = compare (reading O (Quotient.mk (setoid P) a)) 0 := by
  have hnum : reading O (Quotient.mk (setoid P) a) =
      O.toK (S.sem a.num) / O.toK (S.sem a.den) := by
    show IsFractionRing.lift O.injective (denote S (Quotient.mk (setoid P) a)) = _
    rw [denote_mk, value, embed, embed, map_div₀, IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap]
  have hden : O.toK (S.sem a.den) ≠ 0 :=
    (map_ne_zero_iff _ O.injective).mpr ((Semantics.ne_zero_iff S).mpr a.den_ne_zero)
  rw [hnum, compare_div _ _ hden, ← O.sign_correct, ← O.sign_correct]; rfl

end Reading

variable [OrderFaithful P sign]

/-- Executable sign of a fraction. -/
def fracSign : Frac P → Ordering :=
  Quotient.lift (s := setoid P) (repSign sign) (fun a b h => OrderFaithful.elim sign fun _ O => by
    rw [repSign_eq O, repSign_eq O, Quotient.sound h])

theorem fracSign_eq {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] {S : Semantics P D}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K sign)
    (x : Frac P) : fracSign sign x = compare (reading O x) 0 := by
  induction x using Quotient.ind; exact repSign_eq O _

/-- The order decided by the executable sign; it is the order of `K` under any certification. -/
@[instance_reducible] def linearOrder : LinearOrder (Frac P) where
  le a b := fracSign sign (a - b) ≠ .gt
  lt a b := fracSign sign (a - b) = .lt
  le_refl a := OrderFaithful.elim sign fun _ O => by
    rw [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]
  le_trans a b c := OrderFaithful.elim sign fun _ O => by
    simp only [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]; exact le_trans
  le_antisymm a b := OrderFaithful.elim sign fun _ O => by
    simp only [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]
    exact fun h₁ h₂ => reading_injective O (le_antisymm h₁ h₂)
  le_total a b := OrderFaithful.elim sign fun _ O => by
    simp only [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]; exact le_total _ _
  lt_iff_le_not_ge a b := OrderFaithful.elim sign fun _ O => by
    simp only [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, compare_lt_iff_lt, not_lt,
      sub_nonpos, sub_neg]
    exact lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (_ ≠ _))
  toDecidableLT a b := inferInstanceAs (Decidable (_ = _))
  toDecidableEq := inferInstance

theorem le_iff_reading {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] {S : Semantics P D}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K sign)
    (a b : Frac P) : (linearOrder sign).le a b ↔ reading O a ≤ reading O b := by
  show fracSign sign (a - b) ≠ .gt ↔ _
  rw [fracSign_eq sign O, map_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]

theorem lt_iff_reading {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D] {S : Semantics P D}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : OrderedSemantics S K sign)
    (a b : Frac P) : (linearOrder sign).lt a b ↔ reading O a < reading O b := by
  show fracSign sign (a - b) = .lt ↔ _
  rw [fracSign_eq sign O, map_sub, compare_lt_iff_lt, sub_neg]

theorem isStrictOrderedRing :
    letI := linearOrder sign; IsStrictOrderedRing (Frac P) := by
  letI := linearOrder sign
  refine OrderFaithful.elim sign fun _ O => ?_
  have : IsOrderedAddMonoid (Frac P) :=
    ⟨fun a b h c => by
      rw [le_iff_reading sign O] at h ⊢; rw [map_add, map_add]; first | first | exact add_le_add_left h _ | exact add_le_add_right h _ | exact add_le_add_right h _,
     fun a b h c => by
      rw [le_iff_reading sign O] at h ⊢; rw [map_add, map_add]; first | exact add_le_add_left h _ | exact add_le_add_right h _⟩
  have : ZeroLEOneClass (Frac P) :=
    ⟨(le_iff_reading sign O _ _).mpr (by rw [map_zero, map_one]; exact zero_le_one)⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    rw [lt_iff_reading sign O] at ha hb ⊢
    rw [map_zero] at *; rw [map_mul]; exact mul_pos ha hb

end Order

end ExactFraction
