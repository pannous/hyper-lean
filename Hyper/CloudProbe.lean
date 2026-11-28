import Hyper.HyperListFoundation

/-! Cloud probe: a small new fact about the exact HyperList foundation. -/
noncomputable section
namespace HyperListFoundation

variable {K : Type*} [Field K]

/-- Difference of squares at the list level: `(a - b)·(a + b)` and `a·a - b·b`,
built with the HyperList operations `add`, `neg`, `mul`, evaluate to the same
value, i.e. they are `Equivalent`. Proof: push `eval` through via `eval_*`, then `ring`. -/
theorem cloudProbe_diff_squares (a b : Terms K) :
    Equivalent (mul (add a (neg b)) (add a b)) (add (mul a a) (neg (mul b b))) := by
  unfold Equivalent
  simp only [eval_mul, eval_add, eval_neg]
  ring

end HyperListFoundation
