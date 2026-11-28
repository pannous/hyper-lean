import Hyper.HyperListBridge

/-! Compute with lists (`native_decide`), conclude in the root-closed hyperreals. -/

noncomputable section
namespace HyperListBridge.Examples
open HyperListBridge HyperAlgebraic Hypers

def omegaList : HyperList := ofRationalTerms [(1, 1)]
def sqrtOmegaList : HyperList := ofRationalTerms [(1, 1 / 2)]
def cancellingList : HyperList := ofRationalTerms [(1, 0), (-1, 0)]

theorem omegaList_rational : IsRational omegaList := isRational_ofRationalTerms _
theorem sqrtOmegaList_rational : IsRational sqrtOmegaList := isRational_ofRationalTerms _
theorem cancellingList_rational : IsRational cancellingList := isRational_ofRationalTerms _
theorem nil_rational : IsRational [] := isRational_ofRationalTerms []

abbrev ω' := toNumber omegaList omegaList_rational
abbrev sqrtω' := toNumber sqrtOmegaList sqrtOmegaList_rational

theorem toNumber_omegaList : ω' = HyperAlgebraic.omega := by
  apply Subtype.ext
  rw [coe_toNumber, HyperListBridge.coe_omega]
  congr 1
  funext s
  simp [listValue, termValue, omegaList, ofRationalTerms]

/-- A non-canonical list is still the number 0: equality is semantic. -/
theorem cancellingList_is_zero : toNumber cancellingList cancellingList_rational = 0 := by
  rw [← toNumber_nil nil_rational]
  exact toNumber_eq_of_decide _ _ (by native_decide)

/-- √ω < ω, decided on lists. -/
theorem sqrtOmega_lt_omega : sqrtω' < HyperAlgebraic.omega := by
  rw [← toNumber_omegaList, ← lt_iff_toNumber_lt]
  native_decide

/-- The list `ω^(1/2)` is exactly the symbolic root `√ω` of `HyperAlgebraic`. -/
theorem sqrtOmegaList_is_sqrt : sqrtω' = HyperAlgebraic.sqrt HyperAlgebraic.omega := by
  have hsquare : toNumber (sqrtOmegaList * sqrtOmegaList)
      (sqrtOmegaList_rational.mul sqrtOmegaList_rational) = ω' :=
    toNumber_eq_of_decide _ _ (by native_decide)
  have hlistNonneg : 0 ≤ sqrtω' := (toNumber_nonneg_iff _).mpr (by native_decide)
  have homegaNonneg : 0 ≤ HyperAlgebraic.omega := by
    rw [← toNumber_omegaList]; exact (toNumber_nonneg_iff _).mpr (by native_decide)
  refine (mul_self_inj hlistNonneg (sqrt_nonneg _)).mp ?_
  rw [← toNumber_mul, hsquare, toNumber_omegaList, sqrt_mul_self homegaNonneg]

#print axioms sqrtOmega_lt_omega
#print axioms sqrtOmegaList_is_sqrt
#print axioms cancellingList_is_zero

end HyperListBridge.Examples
