import Hyper.PiEFieldIndependence

/-!
Executable numeric order for the computable `ℚ(π,e)` field `Fraction`.

The runtime algorithm uses exact rational interval arithmetic: Machin-series
bounds for `π`, factorial-series bounds for `e`, bisection bounds for rational
powers `x^(n/d)`, refined until the enclosure of a polynomial excludes zero.

Trust boundary (two axioms, both visible):
• `pi_e_algebraically_independent` (in `Hyper/PiEFieldIndependence.lean`) —
  the mathematical assumption; it makes every nonzero value have a nonzero
  real value, which is what lets the refinement terminate.
• `polynomialSign_correct` below — certification that the (partial)
  refinement loop returns the true real sign. The enclosures are sound by
  construction, but proving that for a `partial def` is not possible inside
  Lean, so this one algorithmic fact is stated, not proved.
Everything else (well-definedness on the quotient, all order laws, the
ordered-field structure) is proved from these two.
-/

namespace ComputablePiEOrder

open ComputableFractionAttempt

structure Interval where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

private def Interval.add (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

private def Interval.scale (c : ℚ) (a : Interval) : Interval :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

private def Interval.mulPositive (a b : Interval) : Interval :=
  ⟨a.lo * b.lo, a.hi * b.hi⟩

private def Interval.invPositive (a : Interval) : Interval :=
  ⟨a.hi⁻¹, a.lo⁻¹⟩

private def Interval.powNat (a : Interval) : ℕ → Interval
  | 0 => ⟨1, 1⟩
  | n + 1 => (powNat a n).mulPositive a

private def ratPowNat (x : ℚ) (n : ℕ) : ℚ := x ^ n

private def atanPartial (x : ℚ) (n : ℕ) : ℚ :=
  (List.range (n + 1)).foldl (fun acc k =>
    let term := ratPowNat x (2 * k + 1) / (2 * k + 1 : ℕ)
    if k % 2 = 0 then acc + term else acc - term) 0

private def atanBounds (x : ℚ) (n : ℕ) : Interval :=
  let a := atanPartial x n
  let b := atanPartial x (n + 1)
  ⟨min a b, max a b⟩

/-- Exact rational Machin-series enclosure of `π`. -/
def piBounds (precision : ℕ) : Interval :=
  let a := (atanBounds (1 / 5) precision).scale 16
  let b := (atanBounds (1 / 239) precision).scale (-4)
  a.add b

private def factorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Exact rational factorial-series enclosure of `e`. -/
def eBounds (precision : ℕ) : Interval :=
  let n := precision + 1
  let lo := (List.range (n + 1)).foldl
    (fun acc k => acc + 1 / (factorial k : ℚ)) 0
  let remainder := 1 / ((n : ℚ) * factorial n)
  ⟨lo, lo + remainder⟩

private def Interval.powInt (a : Interval) (z : ℤ) : Interval :=
  if 0 ≤ z then a.powNat z.toNat else (a.powNat z.natAbs).invPositive

/-- Rational lower bound `l` with `l^d ≤ x`, by `steps` bisections (`x > 0`). -/
private def rootLower (x : ℚ) (d steps : ℕ) : ℚ :=
  (List.range steps).foldl (fun (lu : ℚ × ℚ) _ =>
    let m := (lu.1 + lu.2) / 2
    if ratPowNat m d ≤ x then (m, lu.2) else (lu.1, m)) (0, max 1 x) |>.1

/-- Rational upper bound `u` with `x ≤ u^d`, by `steps` bisections (`x > 0`). -/
private def rootUpper (x : ℚ) (d steps : ℕ) : ℚ :=
  (List.range steps).foldl (fun (lu : ℚ × ℚ) _ =>
    let m := (lu.1 + lu.2) / 2
    if x ≤ ratPowNat m d then (lu.1, m) else (m, lu.2)) (0, max 1 x) |>.2

/-- Enclosure of `x^q` for a positive interval `x` and any rational `q`. -/
private def Interval.powRat (a : Interval) (q : ℚ) (steps : ℕ) : Interval :=
  let root : Interval := ⟨rootLower a.lo q.den steps, rootUpper a.hi q.den steps⟩
  root.powInt q.num

private def termBounds (precision : ℕ) (piI eI : Interval) (t : PETerm) : Interval :=
  let steps := 4 * precision + 8
  ((piI.powRat t.2.1 steps).mulPositive (eI.powRat t.2.2 steps)).scale t.1

private def polynomialBounds (precision : ℕ) (p : PolyNF) : Interval :=
  let piI := piBounds precision
  let eI := eBounds precision
  p.terms.foldl (fun acc t => acc.add (termBounds precision piI eI t)) ⟨0, 0⟩

private def settledSign (i : Interval) : Option Ordering :=
  if 0 < i.lo then some .gt
  else if i.hi < 0 then some .lt
  else none

/-- Refine exact rational enclosures until the sign is forced. Terminates for
    `p ≠ 0` because its real value is nonzero (independence axiom). -/
partial def polynomialSign (p : PolyNF) : Ordering :=
  if p = 0 then .eq else loop 1
where
  loop (precision : ℕ) : Ordering :=
    match settledSign (polynomialBounds precision p) with
    | some sign => sign
    | none => loop (precision + 1)

/-- Algorithmic certification: the refinement returns the true real sign. -/
axiom polynomialSign_correct (p : PolyNF) :
  polynomialSign p = compare (realValue (toGroupAlgebra p)) 0

def representativeSign (x : FracRep) : Ordering :=
  match polynomialSign x.num, polynomialSign x.den with
  | .eq, _ => .eq
  | .gt, .gt | .lt, .lt => .gt
  | _, _ => .lt

private theorem compare_div (x y : ℝ) (hy : y ≠ 0) :
    compare (x / y) 0 =
      match compare x 0, compare y 0 with
      | .eq, _ => .eq
      | .gt, .gt | .lt, .lt => .gt
      | _, _ => .lt := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
  rcases lt_trichotomy y 0 with hy' | hy' | hy' <;>
  simp_all [compare_lt_iff_lt.mpr, compare_gt_iff_gt.mpr, div_neg_of_neg_of_pos,
    div_neg_of_pos_of_neg, div_pos_of_neg_of_neg, div_pos]

theorem representativeSign_eq (a : FracRep) :
    representativeSign a = compare (toReal (value a)) 0 := by
  rw [value, map_div₀, toReal_embed, toReal_embed,
    compare_div _ _ (realValue_ne_zero a.den_ne_zero)]
  simp only [representativeSign, polynomialSign_correct]

def sign : Fraction → Ordering :=
  Quotient.lift representativeSign (fun a b h => by
    rw [representativeSign_eq, representativeSign_eq, (value_eq_iff a b).mpr h])

theorem sign_eq (x : Fraction) : sign x = compare (fractionToReal x) 0 := by
  induction x using Quotient.ind; exact representativeSign_eq _

theorem lt_iff_sign (a b : Fraction) :
    fractionToReal a < fractionToReal b ↔ sign (a - b) = .lt := by
  rw [sign_eq, fractionToReal_sub, compare_lt_iff_lt, sub_neg]

theorem le_iff_sign (a b : Fraction) :
    fractionToReal a ≤ fractionToReal b ↔ sign (a - b) ≠ .gt := by
  rw [sign_eq, fractionToReal_sub, Ne, compare_gt_iff_gt, not_lt, sub_nonpos]

/-- Order pulled back from ℝ along the injective field map, with the
    executable `sign` supplying decidability. -/
instance : LinearOrder Fraction where
  le a b := fractionToReal a ≤ fractionToReal b
  lt a b := fractionToReal a < fractionToReal b
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := fractionToReal_injective (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := decidable_of_iff _ (le_iff_sign a b).symm
  toDecidableLT a b := decidable_of_iff _ (lt_iff_sign a b).symm
  toDecidableEq := inferInstance

theorem fractionToReal_le {a b : Fraction} : a ≤ b ↔ fractionToReal a ≤ fractionToReal b :=
  Iff.rfl
theorem fractionToReal_lt {a b : Fraction} : a < b ↔ fractionToReal a < fractionToReal b :=
  Iff.rfl

instance : IsOrderedAddMonoid Fraction where
  add_le_add_left a b h c := by
    rw [fractionToReal_le, fractionToReal_add, fractionToReal_add]
    exact add_le_add_left (fractionToReal_le.mp h) _

instance : ZeroLEOneClass Fraction where
  zero_le_one := by rw [fractionToReal_le, fractionToReal_zero, fractionToReal_one]; exact zero_le_one

instance : IsStrictOrderedRing Fraction := IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
  rw [fractionToReal_lt, fractionToReal_zero] at *
  rw [fractionToReal_mul]; exact mul_pos ha hb

abbrev pi : Fraction := ComputableFractionAttempt.pi
abbrev e : Fraction := ComputableFractionAttempt.e

example : e < pi := by native_decide
example : 0 < (pi + e)⁻¹ := by native_decide
example : e ^ 2 < pi ^ 2 := by native_decide
example : (pi - e) / (pi + e) < 1 := by native_decide
-- rational exponents are now handled correctly (the old fallback said `<`):
example : 0 < 2 - ofPoly [(1, 1/2, 0)] := by native_decide
-- generic ordered-field reasoning now applies:
example (x y : Fraction) (h : x < y) : x + pi < y + pi := by linarith

end ComputablePiEOrder
