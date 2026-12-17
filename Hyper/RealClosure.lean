/-
  The closure of wap's exact reals: why its zero test is right.
  ===============================================================

  The Lean twin of the decision steps in wap's `lib/reals.wap`. A wap Real is a fraction of sums of
  terms `c · √r · π^a · e^x · α₁^k₁ ⋯`, where each `αᵢ` is a *root*: a real root of a polynomial `P`
  whose coefficients are reals made before it, picked out as the one root of `P` between two
  rational bounds `a < α < b`, where `P` changes sign.

  Two facts make `==` exact (no axioms here):

  • `aeval_eq_zero_iff_gcd`: for a root `α` of `P`, a polynomial `Z` vanishes at `α` exactly when
    `gcd(P, Z)` does. wap reads a sum as a polynomial `Z` in its deepest root `α` over the field
    below it and computes `gcd(P, Z)` there: a constant gcd means the sum is not zero.
  • `sign_change_iff`: when `α` is the only root of `P` in `[a, b]` and `g ∣ P` is squarefree, `g`
    vanishes at `α` exactly when `g(a)` and `g(b)` have opposite signs. wap decides those two
    signs from rational bounds, which tell once refined enough, as `g(a), g(b) ≠ 0`.

  The base field below every root, sums of `c · √r · π^a · e^x`, needs the faithfulness of its
  terms in ℝ: `Hyper/Schanuel.lean` (Schanuel's theorem) and Besicovitch for the radicands
  (`Hyper/PiERadicalField.lean`).
-/
import Mathlib

namespace RealClosure

open Polynomial

/-- A root `α` of `P` is a root of `Z` exactly when it is one of `gcd P Z`. -/
theorem aeval_eq_zero_iff_gcd {K L : Type*} [Field K] [DecidableEq K] [Field L] [Algebra K L]
    {P Z : K[X]} {α : L}
    (hP : aeval α P = 0) : aeval α Z = 0 ↔ aeval α (EuclideanDomain.gcd P Z) = 0 := by
  constructor
  · intro hZ
    rw [EuclideanDomain.gcd_eq_gcd_ab P Z]
    simp [hP, hZ]
  · intro hg
    obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right P Z
    rw [hc, map_mul, hg, zero_mul]

/-- A polynomial without a root in `[a, b]` has the same sign at both ends. -/
theorem eval_mul_eval_pos {h : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ x ∈ Set.Icc a b, h.eval x ≠ 0) : 0 < h.eval a * h.eval b := by
  have ha := hno a ⟨le_rfl, hab⟩
  have hb := hno b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · exact mul_pos_of_neg_of_neg ha' hb'
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab h.continuous.continuousOn ⟨ha'.le, hb'.le⟩
    exact absurd hx0 (hno x hx)
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab h.continuous.continuousOn ⟨hb'.le, ha'.le⟩
    exact absurd hx0 (hno x hx)
  · exact mul_pos ha' hb'

/-- The sign test of wap's `has_root`: `α` the only root of `g` in `[a, b]`, strictly inside, and
    `g` squarefree; then `g(α) = 0` exactly when `g` changes sign from `a` to `b`. -/
theorem sign_change_iff {g : ℝ[X]} (hg : Squarefree g) {a b α : ℝ} (ha : a < α) (hb : α < b)
    (honly : ∀ x ∈ Set.Icc a b, g.eval x = 0 → x = α) :
    g.eval a * g.eval b < 0 ↔ g.eval α = 0 := by
  constructor
  · intro hneg
    by_contra hα
    have hno : ∀ x ∈ Set.Icc a b, g.eval x ≠ 0 := fun x hx h0 => hα (honly x hx h0 ▸ h0)
    exact absurd hneg (not_lt.mpr (eval_mul_eval_pos (ha.trans hb).le hno).le)
  · intro hα
    have hroot : IsRoot g α := hα
    set h := g /ₘ (X - C α)
    have hsplit : (X - C α) * h = g := mul_divByMonic_eq_iff_isRoot.mpr hroot
    -- α is a simple root: otherwise (X - C α)² ∣ g against squarefree
    have hhα : h.eval α ≠ 0 := by
      intro h0
      have hdvd : X - C α ∣ h := dvd_iff_isRoot.mpr h0
      obtain ⟨q, hq⟩ := hdvd
      have : (X - C α) * (X - C α) ∣ g := ⟨q, by rw [← hsplit, hq]; ring⟩
      exact not_isUnit_X_sub_C α (hg _ this)
    have hno : ∀ x ∈ Set.Icc a b, h.eval x ≠ 0 := by
      intro x hx h0
      have hgx : g.eval x = 0 := by rw [← hsplit, eval_mul, h0, mul_zero]
      exact hhα (honly x hx hgx ▸ h0)
    have hpos := eval_mul_eval_pos (ha.trans hb).le hno
    have hga : g.eval a = (a - α) * h.eval a := by rw [← hsplit]; simp
    have hgb : g.eval b = (b - α) * h.eval b := by rw [← hsplit]; simp
    rw [hga, hgb]
    have hneg : (a - α) * (b - α) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [hpos, hneg]

/-- The polynomial `Xᵏ - s` of a `k`-th root of a nonzero `s` is squarefree: wap's roots start
    from it, and each divisor of a squarefree polynomial is squarefree again. -/
theorem squarefree_X_pow_sub_C {k : ℕ} (hk : k ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    Squarefree (X ^ k - C s : ℝ[X]) :=
  (separable_X_pow_sub_C s (by exact_mod_cast hk) hs).squarefree

end RealClosure
