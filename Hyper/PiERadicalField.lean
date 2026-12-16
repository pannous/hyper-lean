/-
  ℚ(π, e)′: ℚ(π, e) with the square roots of whole numbers adjoined.
  ===================================================================

  An element is a fraction of two sums of terms `c · √r · π^a · e^b` with `c a b ∈ ℚ` and
  `r` a squarefree positive natural. The Lean twin of the wap library `lib/reals.wap`.

  The cheap computable special case: square roots of whole numbers only, closed under
  `+ − × ÷` without resultants. General computable roots (the full ℚ(π, e)′, roots of sums)
  take the resultant route of `notes/resultants.md`; the noncomputable algebraic closure with
  its own `sqrt` is `Hyper/HyperAlgebraic.lean`.

  • The executable carrier `RadicalPoly` is a finitely supported coefficient function on keys
    `(r, a, b)` (Mathlib's computable `DFinsupp`), so it is canonical by construction: alike
    terms merge, zero terms vanish and `=` is decidable without a hand-written sort. Squarefree
    radicands are part of the key type, and `√r · √s = g · √(r/g · s/g)` with `g = gcd r s`
    keeps them squarefree.
  • `real : RadicalPoly → ℝ`, `Σ c · √r · π^a · e^b`, respects `0 1 + * - ℚ-cast` (proved).
  • It is injective by the one assumption `radical_monomials_linearIndependent`, so the generic
    `Hyper/ExactFraction.lean` makes `RadicalFraction` a proved `Field` with executable
    `+ - * ⁻¹ =` and an injective ring map into ℝ.
-/
import Hyper.PiEFieldIndependence
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Real.Irrational

namespace PiERadicalField

open Real ComputableFractionAttempt

/-! ### Squarefree radicands -/

/-- The radicand of a term: a squarefree natural, so never `0`. -/
abbrev Radicand := {r : ℕ // Squarefree r}

def Radicand.one : Radicand := ⟨1, squarefree_one⟩

theorem squarefree_div_gcd_mul {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) :
    Squarefree (r / r.gcd s * (s / r.gcd s)) := by
  have hg : 0 < r.gcd s := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hr.ne_zero)
  rw [Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hg)]
  exact ⟨hr.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r s)),
    hs.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r s))⟩

/-- `√r · √s = g · √(r/g · s/g)` with `g = gcd r s`: the factor `g` and the new radicand. -/
def Radicand.mul (r s : Radicand) : ℕ × Radicand :=
  (r.1.gcd s.1, ⟨r.1 / r.1.gcd s.1 * (s.1 / r.1.gcd s.1), squarefree_div_gcd_mul r.2 s.2⟩)

theorem sqrt_mul_sqrt (r s : Radicand) :
    √(r.1 : ℝ) * √(s.1 : ℝ) = (r.mul s).1 * √((r.mul s).2.1 : ℝ) := by
  simp only [Radicand.mul]
  set g := r.1.gcd s.1
  obtain ⟨a, ha⟩ : g ∣ r.1 := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ s.1 := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero r.2.ne_zero)
  rw [ha, hb, Nat.mul_div_cancel_left a hg, Nat.mul_div_cancel_left b hg, ← sqrt_mul (by positivity),
    show ((g * a : ℕ) : ℝ) * ((g * b : ℕ) : ℝ) = (g : ℝ) * g * ((a * b : ℕ) : ℝ) by push_cast; ring,
    sqrt_mul (by positivity), sqrt_mul_self (by positivity)]

/-- The largest `f` with `f² ∣ n`. -/
def squareFactor (n : ℕ) : ℕ := Nat.findGreatest (fun f => f * f ∣ n) n

theorem squareFactor_dvd (n : ℕ) : squareFactor n * squareFactor n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [squareFactor]
  · exact Nat.findGreatest_spec (P := fun f => f * f ∣ n) hn (by simp)

theorem squarefree_div_squareFactor {n : ℕ} (hn : n ≠ 0) :
    Squarefree (n / (squareFactor n * squareFactor n)) := by
  set f := squareFactor n
  set s := n / (f * f)
  have hfs : f * f * s = n := Nat.mul_div_cancel' (squareFactor_dvd n)
  have hf : 1 ≤ f := Nat.le_findGreatest (Nat.one_le_iff_ne_zero.mpr hn) (by simp)
  intro x hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; simp [hx] at hfs; exact hn hfs.symm
  have hdvd : f * x * (f * x) ∣ n := hfs ▸ (by
    rw [show f * x * (f * x) = f * f * (x * x) by ring]; exact mul_dvd_mul_left _ hx)
  have hle : f * x ≤ f := Nat.le_findGreatest
    ((Nat.le_mul_self _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)) hdvd
  have : x ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle) hf
  exact Nat.isUnit_iff.mpr (by omega)

theorem sqrt_eq_squareFactor_mul (n : ℕ) :
    √(n : ℝ) = squareFactor n * √((n / (squareFactor n * squareFactor n) : ℕ) : ℝ) := by
  conv_lhs => rw [← Nat.mul_div_cancel' (squareFactor_dvd n)]
  push_cast
  rw [sqrt_mul (by positivity), sqrt_mul_self (by positivity)]

/-! ### Keys and their real values -/

/-- `(r, a, b)` stands for `√r · π^a · e^b`. -/
abbrev RadicalKey := Radicand × ℚ × ℚ

def RadicalKey.unit : RadicalKey := (Radicand.one, 0, 0)

/-- The product of two keys: a whole factor and a key. -/
def RadicalKey.mul (k l : RadicalKey) : ℕ × RadicalKey :=
  ((k.1.mul l.1).1, (k.1.mul l.1).2, k.2 + l.2)

/-- `√r · π^a · e^b`. -/
noncomputable def monomial (k : RadicalKey) : ℝ :=
  √(k.1.1 : ℝ) * monomialValue (Multiplicative.ofAdd k.2)

@[simp] theorem monomialValue_zero : monomialValue (Multiplicative.ofAdd ((0 : ℚ), (0 : ℚ))) = 1 := by
  simp [monomialValue]

theorem monomial_unit : monomial RadicalKey.unit = 1 := by
  simp [monomial, RadicalKey.unit, Radicand.one]

theorem monomial_mul (k l : RadicalKey) :
    monomial k * monomial l = (k.mul l).1 * monomial (k.mul l).2 := by
  simp only [monomial, RadicalKey.mul, ofAdd_add, map_mul]
  linear_combination monomialValue (Multiplicative.ofAdd k.2) *
    monomialValue (Multiplicative.ofAdd l.2) * sqrt_mul_sqrt k.1 l.1

/-! ### The executable carrier -/

/-- `Σ c · √r · π^a · e^b`, as its finitely supported coefficients. -/
structure RadicalPoly where
  coeffs : Π₀ _ : RadicalKey, ℚ

namespace RadicalPoly

theorem coeffs_injective : Function.Injective coeffs := fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl

instance : DecidableEq RadicalPoly := fun p q =>
  decidable_of_iff (p.coeffs = q.coeffs) coeffs_injective.eq_iff

/-- `c · √r · π^a · e^b`. -/
def single (k : RadicalKey) (c : ℚ) : RadicalPoly := ⟨DFinsupp.single k c⟩

/-- The coefficients of `(c · key k) · (d · key l)`. -/
def termProduct (k : RadicalKey) (c : ℚ) (l : RadicalKey) (d : ℚ) : Π₀ _ : RadicalKey, ℚ :=
  DFinsupp.single (k.mul l).2 (c * d * (k.mul l).1)

instance : Zero RadicalPoly := ⟨⟨0⟩⟩
instance : One RadicalPoly := ⟨single RadicalKey.unit 1⟩
instance : Add RadicalPoly := ⟨fun p q => ⟨p.coeffs + q.coeffs⟩⟩
instance : Neg RadicalPoly := ⟨fun p => ⟨-p.coeffs⟩⟩
instance : Mul RadicalPoly :=
  ⟨fun p q => ⟨p.coeffs.sum fun k c => q.coeffs.sum fun l d => termProduct k c l d⟩⟩
instance : RatCast RadicalPoly := ⟨single RadicalKey.unit⟩

/-- `√n` of a whole number: its square factor `f` taken out, `√(f²·s) = f·√s`. -/
def sqrt (n : ℕ) : RadicalPoly :=
  if h : n = 0 then 0
  else single (⟨n / (squareFactor n * squareFactor n), squarefree_div_squareFactor h⟩, 0, 0)
    (squareFactor n)

/-! ### Real value -/

noncomputable def realHom : (Π₀ _ : RadicalKey, ℚ) →+ ℝ :=
  DFinsupp.sumAddHom fun k =>
    (AddMonoidHom.mulRight (monomial k)).comp (Rat.castHom ℝ).toAddMonoidHom

/-- `Σ c · √r · π^a · e^b`. -/
noncomputable def real (p : RadicalPoly) : ℝ := realHom p.coeffs

theorem realHom_apply (f : Π₀ _ : RadicalKey, ℚ) :
    realHom f = ∑ k ∈ f.support, (f k : ℝ) * monomial k := by
  rw [realHom, DFinsupp.sumAddHom_apply]; rfl

theorem realHom_single (k : RadicalKey) (c : ℚ) :
    realHom (DFinsupp.single k c) = c * monomial k := by
  rw [realHom, DFinsupp.sumAddHom_single]; rfl

theorem real_single (k : RadicalKey) (c : ℚ) : real (single k c) = c * monomial k :=
  realHom_single k c

theorem real_zero : real 0 = 0 := map_zero realHom
theorem real_one : real 1 = 1 := by
  show real (single _ 1) = 1; rw [real_single, monomial_unit]; simp
theorem real_add (p q : RadicalPoly) : real (p + q) = real p + real q := map_add realHom _ _
theorem real_neg (p : RadicalPoly) : real (-p) = -real p := map_neg realHom _
theorem real_ratCast (q : ℚ) : real (q : RadicalPoly) = algebraMap ℚ ℝ q := by
  show real (single _ q) = _; rw [real_single, monomial_unit]; simp

theorem real_mul (p q : RadicalPoly) : real (p * q) = real p * real q := by
  show realHom (DFinsupp.sum _ _) = realHom _ * realHom _
  simp only [DFinsupp.sum, map_sum, termProduct, realHom_single]
  rw [realHom_apply, realHom_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  linear_combination -((p.coeffs k : ℝ) * q.coeffs l) * monomial_mul k l

theorem real_sqrt (n : ℕ) : real (sqrt n) = √(n : ℝ) := by
  unfold sqrt
  split_ifs with h
  · simp [h, real_zero]
  · rw [real_single, sqrt_eq_squareFactor_mul]
    simp [monomial]

/-! ### Faithfulness: the one assumption -/

/-- **Assumption:** the reals `√r · π^a · e^b` for distinct keys (`r` squarefree, `a b ∈ ℚ`)
    are linearly independent over ℚ.

    It follows from two classical theorems:
    • π and e are algebraically independent over ℚ (Schanuel's theorem; `Hyper` keeps it as the
      axiom `ComputableFractionAttempt.pi_e_algebraically_independent`, see its doc comment for
      the external Lean proof), hence over the algebraic numbers ℚ̄ (Mathlib:
      `AlgebraicIndependent.extendScalars`), so the monomials `π^a · e^b` are linearly
      independent over the field ℚ(√2, √3, √5, …) ⊂ ℚ̄;
    • the square roots of distinct squarefree naturals are linearly independent over ℚ
      (A. S. Besicovitch, *On the linear independence of fractional powers of integers*,
      J. London Math. Soc. 15 (1940) 3–6); Mathlib does not have it.

    Not derived here: that needs Besicovitch, and the step from the Laurent-monomial form of
    `pi_e_algebraically_independent` to `AlgebraicIndependent` (clearing exponent denominators).
    Restricted to `r = 1` it is `pi_e_algebraically_independent` again. -/
axiom radical_monomials_linearIndependent : LinearIndependent ℚ monomial

theorem realHom_eq_linearCombination (f : Π₀ _ : RadicalKey, ℚ) :
    realHom f = Finsupp.linearCombination ℚ monomial f.toFinsupp := by
  rw [realHom_apply, Finsupp.linearCombination_apply, Finsupp.sum, DFinsupp.toFinsupp_support]
  simp [Rat.smul_def]

theorem real_injective : Function.Injective real := fun p q h => by
  apply coeffs_injective
  rw [← DFinsupp.toFinsupp_toDFinsupp p.coeffs, ← DFinsupp.toFinsupp_toDFinsupp q.coeffs,
    radical_monomials_linearIndependent ((realHom_eq_linearCombination _).symm.trans
      (h.trans (realHom_eq_linearCombination _)))]

/-- The real value is a faithful semantics in ℝ. -/
noncomputable def semantics : ExactFraction.Semantics RadicalPoly ℝ where
  sem := real
  injective := real_injective
  map_zero := real_zero
  map_one := real_one
  map_add := real_add
  map_mul := real_mul
  map_neg := real_neg
  map_ratCast := real_ratCast

instance : ExactFraction.Faithful RadicalPoly := ExactFraction.Faithful.of semantics

end RadicalPoly

/-! ### The field -/

/-- `ℚ(π, e)′`: ℚ(π, e) with square roots of whole numbers, an executable proved field. -/
abbrev RadicalFraction := ExactFraction.Frac RadicalPoly

example : Field RadicalFraction := inferInstance

def ofPoly (p : RadicalPoly) : RadicalFraction := ExactFraction.ofP p
def ofRat (q : ℚ) : RadicalFraction := ExactFraction.ofRat q

def pi : RadicalFraction := ofPoly (RadicalPoly.single (Radicand.one, 1, 0) 1)
def e : RadicalFraction := ofPoly (RadicalPoly.single (Radicand.one, 0, 1) 1)
/-- `√n` of a whole number. -/
def sqrt (n : ℕ) : RadicalFraction := ofPoly (RadicalPoly.sqrt n)

/-- The real number a fraction denotes. -/
noncomputable def toReal : RadicalFraction →+* ℝ :=
  (IsFractionRing.lift (A := ℝ) (K := FractionRing ℝ) (g := RingHom.id ℝ)
    (RingHom.id ℝ).injective).comp
    { toFun := ExactFraction.denote RadicalPoly.semantics
      map_one' := ExactFraction.denote_one _, map_mul' := ExactFraction.denote_mul _
      map_zero' := ExactFraction.denote_zero _, map_add' := ExactFraction.denote_add _ }

theorem toReal_injective : Function.Injective toReal := toReal.injective

theorem toReal_ofPoly (p : RadicalPoly) : toReal (ofPoly p) = RadicalPoly.real p := by
  simp only [toReal, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Function.comp_apply]
  rw [ofPoly, ExactFraction.denote_ofP, ExactFraction.embed, IsFractionRing.lift_algebraMap]; rfl

theorem toReal_ofRat (q : ℚ) : toReal (ofRat q) = q :=
  (toReal_ofPoly _).trans ((RadicalPoly.real_ratCast q).trans (eq_ratCast _ q))
theorem toReal_sqrt (n : ℕ) : toReal (sqrt n) = √(n : ℝ) :=
  (toReal_ofPoly _).trans (RadicalPoly.real_sqrt n)
theorem toReal_pi : toReal pi = π := by
  rw [pi, toReal_ofPoly, RadicalPoly.real_single]; simp [monomial, Radicand.one, monomialValue]
theorem toReal_e : toReal e = exp 1 := by
  rw [e, toReal_ofPoly, RadicalPoly.real_single]; simp [monomial, Radicand.one, monomialValue]

/-! ### Executable examples -/

example : sqrt 2 * sqrt 2 = 2 := by native_decide
example : (sqrt 2 + sqrt 3) ^ 2 = 5 + 2 * sqrt 6 := by native_decide
example : 1 / (1 + pi) * (1 + pi) = 1 := by native_decide
example : (pi ^ 2 - 1) / (pi + 1) = pi - 1 := by native_decide
example : sqrt 2 ≠ sqrt 3 := by native_decide
example : sqrt 8 = 2 * sqrt 2 := by native_decide
example : sqrt 6 / sqrt 3 = sqrt 2 := by native_decide
example : (sqrt 2 * pi + e) / (sqrt 2 * pi + e) = 1 := by native_decide
-- Proved, not evaluated: √2 is no rational number.
example (q : ℚ) : sqrt 2 ≠ ofRat q := fun h =>
  irrational_sqrt_two ⟨q, by rw [← toReal_ofRat, ← h, toReal_sqrt]; norm_num⟩

end PiERadicalField
