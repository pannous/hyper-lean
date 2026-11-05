import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Hyperreal

/-! Finite identities and least-term truncation for the Euler factorial series.
These results work in the exact rational-function model as well as over ℝ. -/

namespace Hyper.Asymptotics.Euler

open scoped BigOperators

variable {K : Type*} [Field K]

/-- The magnitude of the degree-n Euler term at nonnegative x. -/
def term (x : K) (n : ℕ) : K := (n.factorial : K) * x ^ n

theorem term_succ (x : K) (n : ℕ) :
    term x (n + 1) = term x n * ((n + 1 : ℕ) : K) * x := by
  simp only [term, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem term_nonneg {x : K} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ term x n := by
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

/-- When k ≤ 1/x ≤ k+1, the term at k is globally minimal in magnitude.
An equality at either endpoint permits a tie. -/
theorem least_term {x : K} (hx : 0 ≤ x) (k : ℕ)
    (h₁ : (k : K) * x ≤ 1) (h₂ : 1 ≤ ((k + 1 : ℕ) : K) * x) :
    ∀ n, term x k ≤ term x n := by
  have down (n : ℕ) (hn : n < k) : term x (n + 1) ≤ term x n := by
    have hc : ((n + 1 : ℕ) : K) ≤ (k : K) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hratio := (mul_le_mul_of_nonneg_right hc hx).trans h₁
    rw [term_succ, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (term_nonneg hx n)
  have up (n : ℕ) (hn : k ≤ n) : term x n ≤ term x (n + 1) := by
    have hc : ((k + 1 : ℕ) : K) ≤ ((n + 1 : ℕ) : K) := by
      exact_mod_cast Nat.succ_le_succ hn
    have hratio := h₂.trans (mul_le_mul_of_nonneg_right hc hx)
    rw [term_succ, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (term_nonneg hx n)
  intro n
  rcases le_total k n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    clear hkn
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (up (k + d) (by omega))
  · obtain ⟨d, hk⟩ := Nat.exists_eq_add_of_le hnk
    rw [hk]
    have below (j : ℕ) (hj : j < d) : term x (n + j + 1) ≤ term x (n + j) :=
      down (n + j) (by omega)
    clear down up h₁ h₂ hk hnk
    induction d with
    | zero => simp
    | succ d ih =>
      exact (below d (by omega)).trans (ih fun j hj => below j (by omega))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Exact geometric remainder for the integral kernel, prior to integration. -/
theorem kernel_remainder (z : K) (m : ℕ) (hz : 1 + z ≠ 0) :
    (1 + z)⁻¹ - (∑ n ∈ Finset.range m, (-z) ^ n) = (-z) ^ m / (1 + z) := by
  induction m with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]
    field_simp; ring


section Ultrapower

open Filter

/-- Hypernaturals in the same ultrapower as Mathlib's hyperreals. -/
abbrev Hypernat := Germ (hyperfilter ℕ : Filter ℕ) ℕ

/-- The number of retained terms at Mathlib's reciprocal infinitesimal. -/
noncomputable def cutoff : Hypernat := (↑(id : ℕ → ℕ) : Hypernat)

theorem cutoff_infinite (n : ℕ) :
    (↑(fun _ : ℕ => n) : Hypernat) < cutoff := by
  change (↑(fun _ : ℕ => n) : Hypernat) < (↑(id : ℕ → ℕ) : Hypernat)
  exact Germ.coe_lt.mpr (Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    (eventually_gt_atTop n))

/-- The real image of the hypernatural cutoff is exactly the reciprocal gauge. -/
theorem cutoff_cast :
    Germ.map (fun n : ℕ => (n : ℝ)) cutoff = Hyperreal.epsilon⁻¹ := by
  rw [Hyperreal.inv_epsilon]
  rfl

/-- Evaluate a finite Euler term at each representative index. -/
noncomputable def hyperTerm (x : Hyperreal) (n : Hypernat) : Hyperreal :=
  Germ.map₂ (term (K := ℝ)) x n

/-- Retain degrees strictly below m, pointwise on representatives.
`Germ.map₂` makes the operation independent of both representatives. -/
noncomputable def hyperSum (x : Hyperreal) (m : Hypernat) : Hyperreal :=
  Germ.map₂ (fun y n => ∑ j ∈ Finset.range n, term (-y) j) x m

/-- The first omitted term at the reciprocal cutoff is least among all
internal indices. -/
theorem hyper_least_term (n : Hypernat) :
    hyperTerm Hyperreal.epsilon cutoff ≤ hyperTerm Hyperreal.epsilon n := by
  induction n using Germ.inductionOn with
  | _ f =>
    apply Hyperreal.ofSeq_le_ofSeq.mpr
    apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hpos : 0 < (i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hi)
    have hunit : (i : ℝ) * (i : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    apply least_term (inv_nonneg.mpr hpos.le) i hunit.le _ (f i)
    rw [← hunit, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith

end Ultrapower

end Hyper.Asymptotics.Euler

#print axioms Hyper.Asymptotics.Euler.least_term
#print axioms Hyper.Asymptotics.Euler.kernel_remainder
#print axioms Hyper.Asymptotics.Euler.cutoff_infinite
#print axioms Hyper.Asymptotics.Euler.cutoff_cast
#print axioms Hyper.Asymptotics.Euler.hyper_least_term
