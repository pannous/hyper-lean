import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-cutoff power expansions and an ultrafilter lift of a variable cutoff.
The factorial example minimizes the first omitted term. A remainder estimate
for a function with these coefficients is a separate analytic obligation. -/

open Filter
open scoped Asymptotics Topology

namespace Hyper.AsymptoticTruncation

noncomputable section

/-- The first `N` inverse-power terms, with indices 0 through `N - 1`. -/
def partialSum (a : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, a n / s ^ n

/-- Poincaré expansion at positive infinity, tested at each fixed order. -/
def HasExpansion (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (fun s => f s - partialSum a s (n + 1)) =o[atTop]
    (fun s => s ^ (-(n : ℤ)))

theorem exp_flat (n : ℕ) :
    (fun s : ℝ => Real.exp (-s)) =o[atTop] (fun s => s ^ (-(n : ℤ))) := by
  have h := isLittleO_exp_neg_mul_rpow_atTop zero_lt_one ((-(n : ℤ) : ℤ) : ℝ)
  simpa only [neg_one_mul, Real.rpow_intCast] using h

theorem HasExpansion.add_exp {f : ℝ → ℝ} {a : ℕ → ℝ} (h : HasExpansion f a) :
    HasExpansion (fun s => f s + Real.exp (-s)) a := by
  intro n
  convert (h n).add (exp_flat n) using 1
  ext s
  ring

theorem exp_germ_ne_zero :
    (↑(fun s : ℝ => Real.exp (-s)) : Germ (atTop : Filter ℝ) ℝ) ≠ 0 := by
  intro h
  change (↑(fun s : ℝ => Real.exp (-s)) : Germ (atTop : Filter ℝ) ℝ) =
    ↑(fun _ : ℝ => (0 : ℝ)) at h
  obtain ⟨s, hs⟩ := (Germ.coe_eq.mp h).exists
  exact (Real.exp_pos (-s)).ne' hs

/-- The divergent Euler coefficients as a formal power series in the inverse parameter. -/
def eulerCoeff (n : ℕ) : ℝ := (-1) ^ n * (n.factorial : ℝ)

def eulerFormal : PowerSeries ℝ := PowerSeries.mk eulerCoeff

@[simp] theorem coeff_eulerFormal (n : ℕ) :
    PowerSeries.coeff n eulerFormal = eulerCoeff n := by
  simp [eulerFormal]

/-- Magnitude of the Euler term for positive `s`. -/
def magnitude (s : ℝ) (n : ℕ) : ℝ := (n.factorial : ℝ) / s ^ n

theorem magnitude_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < magnitude s n :=
  div_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos hs n)

theorem magnitude_succ (s : ℝ) (n : ℕ) :
    magnitude s (n + 1) = magnitude s n * ((n + 1 : ℝ) / s) := by
  simp only [magnitude, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem magnitude_step_down {s : ℝ} (hs : 0 < s) {n : ℕ}
    (h : (n + 1 : ℝ) ≤ s) : magnitude s (n + 1) ≤ magnitude s n := by
  rw [magnitude_succ]
  exact mul_le_of_le_one_right (magnitude_pos hs n).le ((div_le_one hs).mpr h)

private theorem magnitude_step_up {s : ℝ} (hs : 0 < s) {n : ℕ}
    (h : s ≤ (n + 1 : ℝ)) : magnitude s n ≤ magnitude s (n + 1) := by
  rw [magnitude_succ]
  exact le_mul_of_one_le_right (magnitude_pos hs n).le ((one_le_div hs).mpr h)

private theorem magnitude_tail {s : ℝ} (hs : 0 < s) {k : ℕ}
    (hk : s ≤ (k + 1 : ℝ)) : MonotoneOn (magnitude s) (Set.Ici k) := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro n hn
  apply magnitude_step_up hs
  exact hk.trans (by exact_mod_cast Nat.succ_le_succ hn)

/-- At integral `s = k > 0`, the terms at `k - 1` and `k` tie.
This theorem selects `k`, so the sum includes terms with indices below `k`. -/
theorem least_omitted {k : ℕ} (hk : 0 < k) (m : ℕ) :
    magnitude k k ≤ magnitude k m := by
  have hs : (0 : ℝ) < k := by exact_mod_cast hk
  rcases le_total k m with h | h
  · exact magnitude_tail hs (by linarith) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have down : ∀ j : ℕ, m ≤ j → j ≤ k → magnitude k j ≤ magnitude k m := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n _ ih =>
        intro hnk
        exact (magnitude_step_down hs (by exact_mod_cast hnk)).trans (ih (by omega))
    exact down k h le_rfl

/-- At every fixed positive parameter the magnitudes fail the term test. -/
theorem magnitude_not_tendsto_zero {s : ℝ} (hs : 0 < s) :
    ¬ Tendsto (magnitude s) atTop (𝓝 0) := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt s
  have htail := magnitude_tail hs (show s ≤ (k + 1 : ℝ) by linarith)
  have hbound : ∀ᶠ n in atTop, magnitude s k ≤ magnitude s n :=
    (eventually_ge_atTop k).mono fun _ hn => htail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hn
  exact (not_le_of_gt (magnitude_pos hs k)) (ge_of_tendsto h hbound)

/-- The signed Euler terms fail the term test at every positive parameter. -/
theorem euler_terms_not_tendsto_zero {s : ℝ} (hs : 0 < s) :
    ¬ Tendsto (fun n => eulerCoeff n / s ^ n) atTop (𝓝 0) := by
  intro h
  apply magnitude_not_tendsto_zero hs
  convert h.abs using 1
  · ext n
    simp [magnitude, eulerCoeff, abs_div, abs_mul, abs_pow,
      abs_of_pos hs, abs_of_nonneg (show (0 : ℝ) ≤ n.factorial by positivity)]
  · simp

/-- Stirling gives the exponential scale of the least omitted term on the integer diagonal. -/
theorem least_magnitude_isEquivalent :
    (fun k : ℕ => magnitude k k) ~[atTop]
      (fun k : ℕ => Real.sqrt (2 * k * Real.pi) * Real.exp (-(k : ℝ))) := by
  have h := Stirling.factorial_isEquivalent_stirling.div
    (Asymptotics.IsEquivalent.refl (u := fun k : ℕ => (k : ℝ) ^ k) (l := atTop))
  apply h.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  change Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k / (k : ℝ) ^ k =
    Real.sqrt (2 * k * Real.pi) * Real.exp (-(k : ℝ))
  rw [mul_div_assoc, div_pow,
    div_div_cancel_left' (pow_ne_zero _ hk'), ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]

/-- Natural-valued internal cutoffs in Mathlib's hyperreal index model. -/
abbrev HyperNat := Germ (hyperfilter ℕ : Filter ℕ) ℕ
abbrev HyperReal := Germ (hyperfilter ℕ : Filter ℕ) ℝ

def cutoff : HyperNat := ↑(id : ℕ → ℕ)
def parameter : HyperReal := ↑(fun k : ℕ => (k : ℝ))

/-- Pointwise finite sum descends to the germ quotient in both arguments. -/
def hyperSum (a : ℕ → ℝ) : HyperReal → HyperNat → HyperReal :=
  Germ.map₂ (partialSum a)

def hyperMagnitude : HyperReal → HyperNat → HyperReal :=
  Germ.map₂ magnitude

private theorem hyperfilter_le_atTop : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
  Nat.cofinite_eq_atTop ▸ (hyperfilter_le_cofinite (α := ℕ))

theorem cutoff_infinite (m : ℕ) : Germ.const m < cutoff := by
  change (↑(fun _ : ℕ => m) : HyperNat) < ↑(id : ℕ → ℕ)
  exact Germ.coe_lt.mpr ((eventually_gt_atTop m).filter_mono hyperfilter_le_atTop)

/-- The first omitted term is least among all internal indices, including infinite ones. -/
theorem hyper_least_omitted (M : HyperNat) :
    hyperMagnitude parameter cutoff ≤ hyperMagnitude parameter M := by
  induction M using Germ.inductionOn with
  | _ m =>
    apply Germ.coe_le.mpr
    exact ((eventually_gt_atTop (0 : ℕ)).mono fun k hk =>
      least_omitted hk (m k)).filter_mono hyperfilter_le_atTop

end

end Hyper.AsymptoticTruncation
