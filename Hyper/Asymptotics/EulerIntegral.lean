import Hyper.Asymptotics.Euler
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The analytic Euler integral and its signed finite-truncation bound. -/

namespace Hyper.Asymptotics.Euler

open MeasureTheory Set
open scoped BigOperators

noncomputable section

private def weight (m : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * t ^ m

private theorem weight_integrable (m : ℕ) :
    IntegrableOn (weight m) (Ioi 0) := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  change IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ m) (Ioi 0)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using Real.GammaIntegral_convergent h

private theorem weight_integral (m : ℕ) :
    (∫ t in Ioi (0 : ℝ), weight m t) = m.factorial := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  rw [← Real.Gamma_nat_eq_factorial m, Real.Gamma_eq_integral h]
  simp [weight, Real.rpow_natCast]

private def integrand (x : ℝ) (m : ℕ) (t : ℝ) : ℝ := weight m t / (1 + x * t)

private theorem integrand_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (m : ℕ) :
    0 ≤ integrand x m t ∧ integrand x m t ≤ weight m t := by
  have hd : 1 ≤ 1 + x * t := le_add_of_nonneg_right (mul_nonneg hx ht)
  have hw : 0 ≤ weight m t := by unfold weight; positivity
  exact ⟨div_nonneg hw (zero_le_one.trans hd), div_le_self hw hd⟩

private theorem integrand_integrable {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    IntegrableOn (integrand x m) (Ioi 0) := by
  apply (weight_integrable m).mono_nonneg
  · unfold integrand weight
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact (integrand_bounds hx (le_of_lt ht) m).1
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact (integrand_bounds hx (le_of_lt ht) m).2

/-- The m-th exponentially weighted moment of the Euler kernel. -/
def moment (x : ℝ) (m : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), integrand x m t

private theorem moment_bounds {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ moment x m ∧ moment x m ≤ m.factorial := by
  unfold moment
  rw [← weight_integral m]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact (integrand_bounds hx (le_of_lt ht) m).1
  · apply integral_mono_ae (integrand_integrable hx m) (weight_integrable m)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact (integrand_bounds hx (le_of_lt ht) m).2

private theorem moment_step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    moment x m + x * moment x (m + 1) = m.factorial := by
  rw [moment, moment, ← integral_const_mul, ← integral_add (integrand_integrable hx m)
    ((integrand_integrable hx (m + 1)).const_mul x), ← weight_integral m]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hd : 0 < 1 + x * t := by
    have := mul_nonneg hx (le_of_lt ht)
    linarith
  change Real.exp (-t) * t ^ m / (1 + x * t) +
    x * (Real.exp (-t) * t ^ (m + 1) / (1 + x * t)) = Real.exp (-t) * t ^ m
  rw [← mul_div_assoc, ← add_div, div_eq_iff hd.ne', pow_succ]
  ring

/-- The analytic function in the Euler example. -/
def value (x : ℝ) : ℝ := moment x 0

/-- The exact analytic remainder when degrees strictly below m are retained. -/
theorem integral_remainder {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    value x - (∑ n ∈ Finset.range m, term (-x) n) = (-x) ^ m * moment x m := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, term, ← moment_step hx m, pow_succ]
    ring

/-- The analytic error is bounded by the magnitude of the first omitted term. -/
theorem abs_integral_remainder_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    |value x - (∑ n ∈ Finset.range m, term (-x) n)| ≤ term x m := by
  rw [integral_remainder hx m, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx,
    abs_of_nonneg (moment_bounds hx m).1, term, mul_comm (m.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left (moment_bounds hx m).2 (pow_nonneg hx _)

open Filter in
/-- The analytic value in Mathlib's ultrapower, evaluated independently of truncation. -/
def hyperValue (x : Hyperreal) : Hyperreal := Germ.map value x

open Filter in
/-- At the reciprocal infinitesimal the analytic error is bounded by the
omitted term of every internal truncation. -/
theorem hyper_error_le (n : Hypernat) :
    |hyperValue Hyperreal.epsilon - hyperSum Hyperreal.epsilon cutoff|
      ≤ hyperTerm Hyperreal.epsilon n := by
  refine le_trans ?_ (hyper_least_term n)
  apply abs_le.mpr
  constructor
  · apply Hyperreal.ofSeq_le_ofSeq.mpr
    exact Eventually.of_forall fun i =>
      (abs_le.mp (abs_integral_remainder_le
        (inv_nonneg.mpr (Nat.cast_nonneg i)) i)).1
  · apply Hyperreal.ofSeq_le_ofSeq.mpr
    exact Eventually.of_forall fun i =>
      (abs_le.mp (abs_integral_remainder_le
        (inv_nonneg.mpr (Nat.cast_nonneg i)) i)).2

end

end Hyper.Asymptotics.Euler

#print axioms Hyper.Asymptotics.Euler.integral_remainder
#print axioms Hyper.Asymptotics.Euler.abs_integral_remainder_le
#print axioms Hyper.Asymptotics.Euler.hyper_error_le
