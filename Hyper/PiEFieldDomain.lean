/-
  ℚ[π^ℚ, e^ℚ] has no zero divisors — proved, no axioms.
  =======================================================

  `toAlg` interprets a `PiEField` list in Mathlib's group algebra
  `ℚ[ℚ × ℚ]` (keys = `(πExp, eExp)`), which Mathlib knows is a domain.
  Proved here:
  • `toAlg` commutes with `simplify`, `+`, `-`, `*` (a ring homomorphism on
    representations);
  • `simplify` output is canonical (strictly descending lex keys, nonzero
    coefficients) and canonical lists are determined by their coefficients,
    so `simplify x = simplify y ↔ toAlg x = toAlg y`;
  • hence `simplify` is idempotent and `x * y = 0 → x = 0 ∨ y = 0` on
    canonical values.

  Note: no algebraic-independence assumption about the *real* numbers π, e
  is needed for this. The formal generators are free by construction;
  independence only matters for whether this ring embeds faithfully in ℝ
  (see `Hyper/PiEFieldIndependence.lean`).
-/
import Hyper.PiEField
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace PiEField

abbrev GroupPoly := AddMonoidAlgebra ℚ (ℚ × ℚ)

def key (t : PETerm) : ℚ × ℚ := t.2

def toAlg : PiEField → GroupPoly
  | [] => 0
  | t :: xs => AddMonoidAlgebra.single (key t) t.1 + toAlg xs

def cf (xs : PiEField) (k : ℚ × ℚ) : ℚ :=
  (xs.map fun t => if key t = k then t.1 else 0).sum

@[simp] theorem toAlg_coeff (xs : PiEField) (k : ℚ × ℚ) : (toAlg xs).coeff k = cf xs k := by
  induction xs with
  | nil => simp [toAlg, cf]
  | cons t xs ih =>
    simp [toAlg, cf, ih, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, cf] at *

theorem toAlg_eq_iff (xs ys : PiEField) : toAlg xs = toAlg ys ↔ ∀ k, cf xs k = cf ys k := by
  constructor
  · intro h k; simpa using congrArg (fun p : GroupPoly => p.coeff k) h
  · intro h; ext k; simpa using h k

theorem toAlg_append (xs ys : PiEField) : toAlg (xs ++ ys) = toAlg xs + toAlg ys := by
  induction xs with
  | nil => simp [toAlg]
  | cons t xs ih => simp [toAlg, ih, add_assoc]

theorem toAlg_perm {xs ys : PiEField} (h : xs.Perm ys) : toAlg xs = toAlg ys := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp [toAlg, ih]
  | swap a b l => simp [toAlg]; abel
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem toAlg_mergeAdjacent (xs : PiEField) : toAlg (mergeAdjacent xs) = toAlg xs := by
  fun_induction mergeAdjacent xs with
  | case1 => rfl
  | case2 => rfl
  | case3 a b k rest ih =>
    rw [ih]; simp only [toAlg, key, AddMonoidAlgebra.single_add]; abel
  | case4 => simp_all [toAlg]

/-- Dropping only zero-coefficient terms preserves the value. -/
theorem toAlg_filter (f : PETerm → Bool) (hf : ∀ t, f t = false → t.1 = 0) (xs : PiEField) :
    toAlg (xs.filter f) = toAlg xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    cases h : f t
    · simp [h, toAlg, ih, hf t h]
    · simp [h, toAlg, ih]

theorem toAlg_simplify (xs : PiEField) : toAlg (simplify xs) = toAlg xs := by
  rw [simplify, toAlg_filter _ (by simp), toAlg_mergeAdjacent]
  exact toAlg_perm (List.mergeSort_perm _ _)

theorem toAlg_add (x y : PiEField) : toAlg (x + y) = toAlg x + toAlg y := by
  show toAlg (merge x y) = _
  unfold merge
  split_ifs with hx hy
  · subst hx; simp [toAlg]
  · subst hy; simp [toAlg]
  · rw [toAlg_simplify, toAlg_append]

theorem toAlg_neg (x : PiEField) : toAlg (-x) = -toAlg x := by
  show toAlg (x.map _) = _
  induction x with
  | nil => simp [toAlg]
  | cons t xs ih => simp [toAlg, ih, key, add_comm]

private theorem toAlg_shift (ys : PiEField) (t : PETerm) :
    toAlg (ys.map fun q => (t.1 * q.1, t.2.1 + q.2.1, t.2.2 + q.2.2)) =
      AddMonoidAlgebra.single (key t) t.1 * toAlg ys := by
  induction ys with
  | nil => simp [toAlg]
  | cons q ys ih =>
    simp [toAlg, ih, mul_add, AddMonoidAlgebra.single_mul_single, key]; rfl

theorem toAlg_mul (x y : PiEField) : toAlg (x * y) = toAlg x * toAlg y := by
  show toAlg (simplify _) = _
  rw [toAlg_simplify]
  induction x with
  | nil => simp [toAlg, List.product]
  | cons t xs ih =>
    simp only [List.product, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
    rw [toAlg_append, toAlg, add_mul, ← ih, ← toAlg_shift]
    rfl

/-- The real content: the Laurent ring ℚ[π^ℚ, e^ℚ] has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_mul {x y : PiEField} (h : toAlg (x * y) = 0) :
    toAlg x = 0 ∨ toAlg y = 0 := by
  rw [toAlg_mul] at h
  exact mul_eq_zero.mp h

-- ═══════════════════════════════════════════════════════════════════════════
-- Canonical form: strictly descending lexicographic keys, nonzero coefficients.
-- ═══════════════════════════════════════════════════════════════════════════

/-- `s` comes strictly before `t` in canonical order. -/
def Before (s t : PETerm) : Prop := toLex t.2 < toLex s.2

instance : Trans Before Before Before := ⟨fun h₁ h₂ => lt_trans h₂ h₁⟩

def Canonical (xs : PiEField) : Prop :=
  xs.Pairwise Before ∧ ∀ t ∈ xs, t.1 ≠ 0

theorem lexLE_iff (p q : ℚ × ℚ) : lexLE p q = true ↔ toLex p ≤ toLex q := by
  simp [lexLE, Prod.Lex.toLex_le_toLex]

theorem myle_iff (s t : PETerm) : myle s t = true ↔ toLex t.2 ≤ toLex s.2 := lexLE_iff _ _

theorem pairwise_mergeSort_myle (xs : PiEField) :
    (xs.mergeSort myle).Pairwise (fun s t => toLex t.2 ≤ toLex s.2) := by
  have := List.pairwise_mergeSort (le := myle)
    (fun a b c hab hbc => (myle_iff _ _).mpr (le_trans ((myle_iff _ _).mp hbc) ((myle_iff _ _).mp hab)))
    (fun a b => by
      rcases le_total (toLex b.2) (toLex a.2) with h | h
      · simp [(myle_iff a b).mpr h]
      · simp [(myle_iff b a).mpr h]) xs
  exact this.imp (fun h => (myle_iff _ _).mp h)

theorem mergeAdjacent_head_key (xs : PiEField) :
    (mergeAdjacent xs).head?.map Prod.snd = xs.head?.map Prod.snd := by
  induction xs using mergeAdjacent.induct with
  | case1 => simp [mergeAdjacent]
  | case2 x => simp [mergeAdjacent]
  | case3 r₁ x₁ r₂ rest ih => rw [mergeAdjacent, if_pos rfl]; simpa using ih
  | case4 r₁ x₁ r₂ x₂ rest h _ => rw [mergeAdjacent, if_neg h]; simp

theorem isChain_mergeAdjacent (xs : PiEField)
    (h : xs.Pairwise (fun s t => toLex t.2 ≤ toLex s.2)) :
    (mergeAdjacent xs).IsChain Before := by
  induction xs using mergeAdjacent.induct with
  | case1 => simp [mergeAdjacent]
  | case2 x => simp [mergeAdjacent]
  | case3 r₁ x₁ r₂ rest ih =>
    rw [mergeAdjacent, if_pos rfl]
    apply ih
    simp only [List.pairwise_cons, List.mem_cons] at h ⊢
    exact ⟨fun a ha => h.1 a (Or.inr ha), h.2.2⟩
  | case4 r₁ x₁ r₂ x₂ rest hne ih =>
    rw [mergeAdjacent, if_neg hne, List.isChain_cons]
    simp only [List.pairwise_cons, List.mem_cons] at h
    refine ⟨fun y hy => ?_, ih (List.pairwise_cons.mpr ⟨fun a ha => h.2.1 a ha, h.2.2⟩)⟩
    have hk := mergeAdjacent_head_key ((r₂, x₂) :: rest)
    rw [hy] at hk
    simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hk
    show toLex y.2 < toLex x₁
    rw [hk]
    exact lt_of_le_of_ne (h.1 _ (Or.inl rfl)) (fun he => hne (toLex.injective he).symm)

theorem canonical_simplify (xs : PiEField) : Canonical (simplify xs) := by
  refine ⟨?_, ?_⟩
  · exact (List.isChain_iff_pairwise.mp
      (isChain_mergeAdjacent _ (pairwise_mergeSort_myle xs))).filter _
  · intro t ht; simpa using (List.mem_filter.mp ht).2

theorem cf_cons (t : PETerm) (l : PiEField) (k : ℚ × ℚ) :
    cf (t :: l) k = (if t.2 = k then t.1 else 0) + cf l k := by
  simp only [cf, key, List.map_cons, List.sum_cons]
  congr 1

theorem cf_eq_zero_of_lt (l : PiEField) (k : ℚ × ℚ) (h : ∀ s ∈ l, toLex s.2 < toLex k) :
    cf l k = 0 := by
  induction l with
  | nil => simp [cf]
  | cons s l ih =>
    rw [cf_cons, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    have := h s List.mem_cons_self
    simp [show s.2 ≠ k from fun he => by rw [he] at this; exact lt_irrefl _ this]

/-- A canonical list is determined by its coefficients. -/
theorem canonical_ext {xs ys : PiEField} (hx : Canonical xs) (hy : Canonical ys)
    (h : ∀ k, cf xs k = cf ys k) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons t ys =>
      exfalso
      have := h t.2
      rw [cf_cons, cf_eq_zero_of_lt ys t.2 (fun u hu => (List.pairwise_cons.mp hy.1).1 u hu)] at this
      simp [cf] at this
      exact hy.2 t List.mem_cons_self this.symm
  | cons s xs ih =>
    cases ys with
    | nil =>
      exfalso
      have := h s.2
      rw [cf_cons, cf_eq_zero_of_lt xs s.2 (fun u hu => (List.pairwise_cons.mp hx.1).1 u hu)] at this
      simp [cf] at this
      exact hx.2 s List.mem_cons_self this
    | cons t ys =>
      have hxs := List.pairwise_cons.mp hx.1
      have hys := List.pairwise_cons.mp hy.1
      have below_s := cf_eq_zero_of_lt xs s.2 hxs.1
      have below_t := cf_eq_zero_of_lt ys t.2 hys.1
      rcases lt_trichotomy (toLex s.2) (toLex t.2) with hlt | heq | hgt
      · exfalso
        have := h t.2
        rw [cf_cons, cf_cons, below_t,
          cf_eq_zero_of_lt xs t.2 (fun u hu => lt_trans (hxs.1 u hu) hlt)] at this
        simp [show s.2 ≠ t.2 from fun he => by rw [he] at hlt; exact lt_irrefl _ hlt] at this
        exact hy.2 t List.mem_cons_self this.symm
      · have hk : s.2 = t.2 := toLex.injective heq
        have hc : s.1 = t.1 := by
          have := h s.2
          rw [cf_cons, cf_cons, below_s, hk, below_t] at this
          simpa using this
        have : s = t := Prod.ext hc hk
        subst this
        congr 1
        apply ih ⟨hxs.2, fun u hu => hx.2 u (List.mem_cons_of_mem _ hu)⟩
          ⟨hys.2, fun u hu => hy.2 u (List.mem_cons_of_mem _ hu)⟩
        intro k
        have := h k
        rw [cf_cons, cf_cons] at this
        linarith
      · exfalso
        have := h s.2
        rw [cf_cons, cf_cons, below_s,
          cf_eq_zero_of_lt ys s.2 (fun u hu => lt_trans (hys.1 u hu) hgt)] at this
        simp [show t.2 ≠ s.2 from fun he => by rw [he] at hgt; exact lt_irrefl _ hgt] at this
        exact hx.2 s List.mem_cons_self this

theorem simplify_eq_of_toAlg_eq {xs ys : PiEField} (h : toAlg xs = toAlg ys) :
    simplify xs = simplify ys := by
  apply canonical_ext (canonical_simplify xs) (canonical_simplify ys)
  rw [← toAlg_eq_iff, toAlg_simplify, toAlg_simplify, h]

theorem simplify_idempotent (xs : PiEField) : simplify (simplify xs) = simplify xs :=
  simplify_eq_of_toAlg_eq (toAlg_simplify xs)

end PiEField

namespace PiEField

theorem toAlg_zero : toAlg (0 : PiEField) = 0 := by
  rfl

theorem simplify_zero : simplify (0 : PiEField) = 0 := by
  show simplify [] = []; simp [simplify, mergeAdjacent]

theorem eq_zero_of_toAlg_eq_zero {x : PiEField} (hx : simplify x = x) (h : toAlg x = 0) :
    x = 0 := by
  rw [← hx, simplify_eq_of_toAlg_eq (h.trans toAlg_zero.symm), simplify_zero]

/-- No zero divisors on canonical values (`simplify x = x`). -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {x y : PiEField}
    (hx : simplify x = x) (hy : simplify y = y) (h : x * y = 0) : x = 0 ∨ y = 0 :=
  (eq_zero_or_eq_zero_of_mul (by rw [h, toAlg_zero])).imp
    (eq_zero_of_toAlg_eq_zero hx) (eq_zero_of_toAlg_eq_zero hy)

end PiEField
