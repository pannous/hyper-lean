import Hyper.HyperTranscendental
/-! Condensed from the old Float-struct probes (cos_issue, debug_cos, simple_cos, test_cos,
test_cos_simple, trace_cos, factorials): their outcome checks, on the exact `R*` series. -/
open Hypers Hypers.HyperLists

-- factorials (test_cos, factorials)
example : factQ 0 = 1 := by native_decide
example : factQ 2 = 2 := by native_decide
example : factQ 10 = 3628800 := by native_decide

-- cos 0 = 1, sin 0 = 0 (the original cos(0) bug: cos_issue, debug_cos, simple_cos, trace_cos)
example : hcos (0 : R*) = 1 := by native_decide
example : hsin (0 : R*) = 0 := by native_decide

-- cos 0.1 and sin 0.1 (test_cos_simple): within 10⁻¹² of the true values
-- cos 0.1 = 0.995004165278025766…, sin 0.1 = 0.099833416646828152…
def tenth : R* := embedQ (1 / 10)
example : |coeffAt (hcos tenth) 0 - 995004165278025766 / 10 ^ 18| < (1 / 10 ^ 12 : 𝔽) := by
  native_decide
example : |coeffAt (hsin tenth) 0 - 99833416646828152 / 10 ^ 18| < (1 / 10 ^ 12 : 𝔽) := by
  native_decide
example : isReal (hcos tenth) = true := by native_decide
