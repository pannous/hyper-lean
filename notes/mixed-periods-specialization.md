# Mixed periods: specialization audit, 2026-11-28  

The handover's central mixed division theorem remains unproved. The new Lean  
module `Hyper/MixedPeriods/Specialization.lean` proves the quotient descent  
equivalence, a sufficient division criterion, and an explicit obstruction.  
It imports only Mathlib. The analytic hypotheses are not axioms or conclusions.  

## Checked primary sources  

- Fischler–Rivoal, [2026 paper](https://arxiv.org/pdf/2610.16603),  
  Proposition 3.1, pp. 5–7: the numerical E-value phase map is constructed  
  using division, uniqueness, and holomorphy at 1. Section 6 gives the sum  
  of exponential translates of V0, without asserting directness.  
- Fischler–Rivoal, [2024 paper](https://arxiv.org/html/2301.13518),  
  Conjecture 3 and Theorem 4: mixed division is conjectural; the paragraph  
  after Theorem 4 explicitly identifies failure of multiplicative closure.  
  Section 2.1 also mentions a complicated polynomial generalization, so  
  polynomial mixed classes are not an entirely new research direction.  
- Ovidiu Costin, [course notes](https://people.math.osu.edu/costin.9/7652/C1.pdf),  
  section 2.2a: lateral sums of Euler's series differ by an exponential term.  

## A concrete obstruction to unrestricted summation directions  

Consider H(z) = sum_{n>=0} n! z^(-n-1). Its Borel transform is 1/(1-t).  
Let H_upper and H_lower be Laplace integrals bypassing t=1 above and below,  
respectively. The residue of exp(-zt)/(1-t) at 1 is -exp(-z).  
Contour subtraction gives  

    H_upper(z) - H_lower(z) = 2 pi i exp(-z).  

At z=1 write d_upper - d_lower = 2 pi i exp(-1).  
If a coefficient ring C contains both lateral values and 2 pi i, then the  
group-algebra evaluation map C[K^+] -> complex numbers has the nonzero kernel  
element  

    (d_upper - d_lower)[0] - (2 pi i)[-1].  

It is nonzero because the phases 0 and -1 are distinct and 2 pi i is nonzero.  
No inverse of pi is needed for this argument. Thus a map fixing both lateral  
values and pi while sending exp(-1) to the formal phase [-1] cannot exist.  
The same obstruction affects a conjugation-closed enlargement containing  
one lateral value: conjugation supplies the other for this real series.  

This does NOT refute the stated V0 conjecture. The papers fix one lateral  
convention; membership of the opposite lateral value in that same D or V0  
has not been established. The obstruction rules out forgetting that convention  
or freely closing the proposed coefficient ring under conjugation/continuation.  
The contour argument here is mathematical analysis, not yet formalized in Lean.  

## Precise next research target  

Fix a single compatible summation convention. For a coefficient subring C  
containing algebraic numbers and pi, first ask whether evaluation C[T] -> C[e]  
is injective. This is equivalent to e being transcendental over Frac(C).  
For C = algebraic_numbers[pi], it is already equivalent to the original  
algebraic-independence problem, using transcendence of pi. A formal variable  
or a larger function class alone supplies no progress on that injectivity.  

The analytic task is to construct the function ring and phase map independently,  
prove division within that ring, and retain holomorphy of every phase coefficient  
at 1. The Lean division theorem records exactly the resulting algebraic step.  
An explicit test case is the handover's Ein identity; its separate terms have  
phases that must cancel. That identity itself supplies no injectivity theorem.  

## Project dependency audit  

The current real coefficient interpretation imports the existing  
`schanuel` axiom (through `pi_e_algebraically_independent`) and the order implementation uses  
`polynomialSign_correct`. They must not enter an unconditional proof here.  
The pre-existing finite-list foundation audit runs successfully, but its  
`raw_lists_differ` example reports a generated native_decide axiom in addition  
to the three standard Lean axioms. This is outside the new module.  

No proof of algebraic independence, mixed division, or directness of V0's  
exponential decomposition has been obtained. The other 2026 preprints in the  
handover were not audited during this pass.  

## Validation  

`lake build Hyper.MixedPeriods.Specialization` and  
`lake env lean probes/mixed_periods_specialization.lean` pass. All four audited  
research theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.  
The preserved pre-existing edits also pass the targeted build of  
`Hyper.CoefficientBackend` and `Hyper.PiEFieldIndependence`; that build replays  
existing linter warnings. The full repository suite was not run.  
