# Euler asymptotics in hyper-lean

Audit baseline [595f2d4](https://github.com/pannous/hyper-lean/tree/595f2d4f55d5f537f97e2e9fee7d9c3db75238c7). Lean is pinned to 4.34.1 and Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612.

## Repository audit

| Baseline source | Implementation and proof boundary |
|---|---|
| [HyperReal.lean](../Hyper/HyperReal.lean#L36), [HyperList.lean](../Hyper/HyperList.lean#L575) | The public compatibility alias HyperReal is a finite list of rational coefficients and rational powers of ω. Normalization merges exponents. leadSign, lead, least, standard, near and finite/infinite predicates inspect the normal form. standard extracts a constant coefficient even on infinite inputs. Raw-list equality is structural. The eq_of_simplify_eq axiom at line 761 is unsound since distinct lists can normalize identically. The Field instance leaves mul_inv_cancel unfinished at line 1309. Several closed executable facts use native_decide. |
| [HyperListFoundation.lean](../Hyper/HyperListFoundation.lean#L80), [HyperListSemantics.lean](../Hyper/HyperListSemantics.lean#L11) | The former builds exact fractions of integer-exponent terms via exactEquiv with RatFunc K. The latter interprets rational-exponent lists in AddMonoidAlgebra ℚ ℚ and its fraction field. interpret_eq_iff, interpret_add, interpret_mul and exactValue_eq_iff use mathematical equality. These are finite-list models. ComputableFractionAttempt.lean and ComputablePiEOrder.lean are experimental and contain additional axioms. |
| [OrderedRational.lean](../Hyper/OrderedRational.lean#L40), [EventualValue.lean](../Hyper/EventualValue.lean#L134) | The exact base is RatFunc K with scoped order given by the leading sign of its normalized numerator. omega is X and epsilon is X⁻¹. See constant_lt_omega, epsilon_lt_constant, epsilon_mul_omega and mixed_inverse. toGerm maps fractions to eventual real values at +∞. The natural valuation is mathematically deg denominator − deg numerator. The leading coefficient is the ratio of leading coefficients. Neither is exposed as a project valuation and residue API. |
| [HyperAlgebraic.lean](../Hyper/HyperAlgebraic.lean#L107) | Number consists of real germs at +∞ admitting an eventually continuous representative and algebraic over the rational-function base. inv_mem, the field and order instances, lt_iff_eventually, ofBase, nthRoot_pow and exists_pow_eq_of_odd provide exact ordered algebra and roots. The file does not prove real closedness or a Puiseux representation theorem, or implement general differentiation/integration. rep is noncomputable. |
| [AlgebraicTransfer.lean](../Hyper/AlgebraicTransfer.lean#L15), [AlgebraicOrder.lean](../Hyper/AlgebraicOrder.lean#L22) | transfer lifts universal closure of implemented quantifier-free formulas with arithmetic, inverse, square root, real constants, equality and order. Its language has no natural-number sort, floor, factorial or internal set universe. IsO and Approx give real-coefficient gauge bounds in RatFunc ℝ with arithmetic and scaling lemmas. Ratio asymptotics and all-orders separation are separate properties. |
| [ContextIntegral.lean](../Hyper/ContextIntegral.lean#L14), [HyperIntegral.lean](../Hyper/HyperIntegral.lean#L73), [HyperTranscendental.lean](../Hyper/HyperTranscendental.lean#L34) | Context.integral is a normalized standard finite weighted sum. Legacy powerSum and shiftedPowerSum evaluate Faulhaber polynomials at algebraic cutoffs. This supplies closed-form polynomial substitution without constructing a set of ω indices. hexp, hsin and hcos are finite Taylor approximants. HyperList's hderiv and hint shift exponents. They do not implement differentiation or antidifferentiation. |
| [HyperHahn.lean](../Hyper/theory/HyperHahn.lean#L38), [HyperLaurent.lean](../Hyper/old/HyperLaurent.lean) | Existing Hahn experiments use single and Mathlib's field inverse. In the least-exponent order a small monomial has positive exponent. HyperHahn's assignment of −1 to eps is compatible with its inverse identity but cannot justify the desired order. |

The exact ordered fields are non-Archimedean and hence fail Dedekind completeness. The positive standard integers are bounded above by ω. If they had supremum s, then s−1 would still be an upper bound. The ε-adic completion of the rational-function field is the Laurent series field. This completeness has a different meaning.

### Mathlib and other formalizations

The pinned Mathlib Analysis/Real/Hyperreal.lean builds an ultrapower with ofSeq, order and the reciprocal infinitesimal. Order/Filter/Germ/Basic.lean has coe_eq, map, map₂ and coe_le. ModelTheory/Ultraproducts.lean gives first-order Łoś machinery. Pointwise lifting of the finite theorem in this branch does not require encoding the many-sorted internal signature in that machinery. Algebra/Order/Archimedean/Class.lean and Algebra/Order/Ring/StandardPart.lean supply magnitude classes and standard part. Analysis/Polynomial/Basic.lean gives Polynomial.isEquivalent_atTop_div. Analysis/SpecialFunctions provides Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero, GammaIntegral_convergent, Gamma_nat_eq_factorial and Stirling.tendsto_stirlingSeq_sqrt_pi. Analysis/Asymptotics provides real-filter big-O and little-o.

Use RingTheory/PowerSeries, LaurentSeries and HahnSeries/{Basic,Multiplication,Summable,Valuation,Lex}. Hahn summability controls supports and coefficient contributions. HahnEmbedding concerns ordered groups. This audit identified no general log-exp transseries or Borel–Laplace API in pinned Mathlib. Isabelle/HOL has certified multiseries asymptotics for a class of exp-log expressions. The AFP exponential-integral development includes asymptotic expansions of Ei. [Isabelle multiseries](https://pruvisto.org/pubs/real_asymp.html) · [AFP exponential integral](https://isa-afp.org/entries/Exp_Log_Integral.html)

## Obstruction in the current field

Write s=ω and ε=1/s. Suppose a nonzero y in Number satisfies y=o(s⁻ⁿ) for every standard n. Clear denominators in its polynomial relation and divide out the lowest power of y, using eventual nonvanishing. The resulting equation has nonzero constant coefficient p₀(s). Divide by p₀. Every other coefficient grows at most polynomially and multiplies a positive power of y, so the equation tends to 1=0. In particular exp(−s) cannot belong to Number. Completing the rank-one rational-function field in its natural valuation still leaves no nonzero element with valuation greater than every integer.

The analytic Euler germ is itself transcendental over ℝ(s). By the convergent Puiseux theorem an algebraic branch at ε=0 has a convergent Puiseux expansion. Successive leading-term comparison with its Poincaré expansion would force the fractional-power coefficients to vanish and the integer coefficients to be the factorial sequence, which has zero radius of convergence. Both obstructions are mathematical arguments outside the Lean proof of concept. [Convergent Newton–Puiseux theorem](https://www.lab.twcu.ac.jp/~osada/B73-1.pdf)

## Euler test case

Let m=N+1 be the number of retained terms, Pₘ the truncation and Aₘ=m!xᵐ the first omitted magnitude. Finite geometric division gives

$$
R_m=F-P_m=(-x)^m\int_0^\infty\frac{e^{-t}t^m}{1+xt}\,dt,\qquad 0<|R_m|\le A_m\quad(x>0).
$$

For fixed m, dominated convergence gives the leading signed remainder and the Poincaré expansion. For fixed positive x, Aₘ₊₁/Aₘ=(m+1)x eventually exceeds any fixed bound, so the series diverges. For m=floor(1/x), Aₘ is globally least, with a tie at integer 1/x. This minimizes the bound. To optimize the actual error let Mₘ be the moment in the integral above. Integration by parts in the derivative of tᵐ⁺¹ exp(−t)/(1+xt) gives

$$
m < \frac{M_{m+1}}{M_m}=m+1-\mathbb E_w\!\left[\frac{xT}{1+xT}\right]<m+1,
$$

where w is the normalized integrand for Mₘ. The ratio of actual errors is xMₘ₊₁/Mₘ. A minimizing m is therefore floor or ceiling of 1/x, and is exactly 1/x when that value is an integer.

For any m=1/x+O(1), Stirling gives Aₘ ∼ √(2π/x) exp(−1/x). The normalized moment Mₘ/m! is the expectation of 1/(1+xT) for T of Gamma shape m+1 and rate 1. Since xT tends to 1 in mean square, the expectation tends to 1/2. Thus the actual error magnitude is asymptotic to ½√(2π/x) exp(−1/x). Its sign is determined by the parity of m. The power prefactor matters when comparing the error to the exponential monomial.

Dividing the n-th formal coefficient by n! gives Borel transform 1/(1+ξ). Its positive-ray Laplace transform, normalized by 1/x, equals F by ξ=xt. Equivalently F(x)=exp(1/x)E₁(1/x)/x. The Borel singular ray is negative. The residue at ξ=−1 gives a lateral difference of 2πi exp(1/x)/x up to contour orientation. The positive-ray optimal error is a different quantity. [DLMF](https://dlmf.nist.gov/8.20) · [Sauzin](https://arxiv.org/abs/1405.0356)

The formal series solves x²y′+(1+x)y=1 uniquely by coefficient recursion. Sectorial analytic solutions differ by C exp(1/x)/x. Boundedness selects the positive-ray solution, since the homogeneous term grows there. It is flat on sectors about the negative ray where Re(1/x)<0. On the positive ray, F+C exp(−1/x) shares the power expansion but generally solves a different ODE. This distinguishes missing information in power coefficients from ambiguity for a specified equation.

### Internal evaluation

In an ultrapower with a free ultrafilter U over ℕ, represent a positive infinitesimal by [xᵢ]. Use mᵢ=floor(1/xᵢ) on the U-large positive set and a default elsewhere. M=[mᵢ] exceeds every standard natural, and the natural-to-real lift gives Mε infinitesimally close to 1. The hyperfinite sum is [Pₘᵢ(xᵢ)], independent of representatives. The analytic value is a separate lift [F(xᵢ)]. Its error bound lifts pointwise without a general transfer theorem. For the Mathlib reciprocal infinitesimal, mᵢ=i and Mε=1 exactly. The internal remainder is nonzero because the pointwise remainder is strictly nonzero on the positive set. Taking standard part erases it. The repository's ordered fields by themselves provide no internal hypernatural sort or operations.

An ordinary eventual germ also represents the family x↦P_floor(1/x)(x) without a choice of ultrafilter. Its difference from F changes sign arbitrarily close to zero, so the two cannot coexist in a subfield ordered by eventual comparison. Restricting the cutoff to even parity restores an eventual sign and retains the same optimal scale in this example. The ultrapower chooses a parity for any internal cutoff but gives no canonical analytic summation procedure.

## File-by-file extension plan

| File | Interface and proof sketch |
|---|---|
| [Euler.lean](../Hyper/Asymptotics/Euler.lean) | Generic Euler term and finite kernel identity. Compare successive magnitudes and induct either side of the cutoff. Use a common Germ filter for the real and natural sorts. Germ.map₂ lifts the term and finite partial sum. |
| [EulerIntegral.lean](../Hyper/Asymptotics/EulerIntegral.lean) | Define the analytic moment on Ioi 0, establish integrability by Gamma domination, and use the moment recurrence to obtain the exact signed remainder and first-omitted-term bound. Lift the analytic value and combine the pointwise bound with the internal least-term theorem. |
| Proposed Hyper/Asymptotics/AlgebraicValuation.lean | Import EventualValue and HyperAlgebraic. Start with the rational leading monomial via Polynomial.isEquivalent_atTop_div and package valuation, with a distinguished zero value. Prove equivalence with AlgebraicOrder.IsO inequalities. Formalize the direct polynomial-relation proof of the no-flat theorem before developing Puiseux machinery. |
| Proposed Hyper/Asymptotics/EulerGerm.lean | Generalize the canonical cutoff by lifting floor of reciprocal for an arbitrary positive infinitesimal. Apply Mathlib Stirling and gamma moments on the real side before lifting the sharp scale. |
| Proposed Hyper/Asymptotics/TwoScale.lean | Use HahnSeries (ℤ ×ₗ ℤ) K or equivalent iterated Laurent fields. Assign q the exponent (1,0) and ε the exponent (0,1), with positive exponents small. Prove q≪εⁿ for every standard n, then q²≪q. Reuse Hahn convolution, valuation and summability. |
| Proposed Hyper/Asymptotics/TwoScaleDerivation.lean | Set D(qᵏεⁿ)=nqᵏεⁿ⁻¹+kqᵏεⁿ⁻² for D=d/dε and q=exp(−1/ε). Control the support by two translates and prove Leibniz coefficientwise with finite contributions. Integration in nonzero k sectors is triangular by leading degree. The residue ε⁻¹ in the k=0 sector requires log. |
| Proposed Hyper/Asymptotics/SectorialEuler.lean | Establish positive-ray Borel–Laplace equality by substitution, then the negative-ray residue jump with orientation, continuation and growth conditions. Package the formal series, analytic realization and error certificate separately. |

The formal factorial series has well-ordered support in {(0,n): n≥0}. Adding q changes the Hahn element while leaving every power coefficient fixed. Finite polynomials in ε and q embed faithfully into real germs by division by the least monomial and taking a limit. Extend to fractions by eventual nonvanishing. This proof does not evaluate infinite Hahn support. For composition, start with substitution into the power sector at positive valuation. Substitution into exponential sectors needs support control and sometimes new monomials. For example ε↦2ε needs q¹ᐟ². Encoding the leading truncation-error magnitude as a monomial also requires ε⁻¹ᐟ², so enlarge the second coordinate to ℚ before claiming that certificate as a single Hahn monomial. A parity-oscillating signed error is still outside the ordered real-germ interpretation. General log-exp closure requires iterated monomial groups with compatible exponential, logarithm, derivation and composition. Stokes data additionally requires complex directions and analytic continuation.

## Expressiveness, exactness and effectiveness

| Framework | Exactness, closure and cost |
|---|---|
| Existing algebraic germs | Exact ordered algebraic branches with positive roots. Effective general arithmetic would additionally need a branch representation and root isolation. The field has no flat corrections over the power scale. |
| Ultrapower hyperreals | Pointwise lifts preserve actual values and internal residuals, but equality and a classically chosen ultrafilter give no algorithm for coefficients, a symbolic normal form, or an intrinsic derivative on individual values. |
| Levi-Civita and Hahn fields | Levi-Civita uses left-finite rational support. Hahn allows well-ordered supports and, with higher-rank exponents, whole sectors at scales smaller than every power. Both store divergent coefficients formally. Analytic realization requires additional data. |
| Log-exp transseries and differential-valued fields | Iterated scales and compatible derivations support formal solutions of differential equations in specified classes. Algorithms require effective coefficient and support descriptions. Differential-valued field axioms govern compatibility and solvability without assigning sectorial sums. [Aschenbrenner–van den Dries–van der Hoeven](https://www.texmacs.org/joris/mt/mt-abs.html) |
| Surreals | A proper-class ordered field with canonical monomials, exponentiation and a compatible derivation due to Berarducci–Mantova. This structure gives no built-in algorithm for Euler's sectorial value. [Berarducci–Mantova](https://ems.press/journals/jems/articles/15252) |
| D-finite and hypergeometric | The Euler example is already D-finite and its formal series is a divergent ₂F₀(1,1;;−x). Linear ODEs and recurrences are effective within their classes. Boundary data or a summation convention fixes analytic values. |
| Borel summation and resurgence | Under growth and continuation hypotheses, directional sums produce analytic functions and singularities can determine Stokes jumps. Computability of jumps and certified evaluation are problem-specific. [Sauzin](https://arxiv.org/abs/1405.0356) |

In the algebraic germ field a derivation can be obtained in characteristic zero by differentiating the minimal polynomial, giving y′=−(∂ₛP)(s,y)/(∂ᵧP)(s,y). Identifying it with the derivative of real representatives requires eventual implicit differentiability. Integration already leaves the field for 1/s. In a Hardy field of smooth germs, differentiation is intrinsic to the germ, unlike a pointwise ultrapower value.

The constructive target is a certified local representation containing a recurrence or ODE, coefficient procedure, formal multi-scale solution, and an analytic realization with sector, boundary data and error certificate. Prioritize the no-flat obstruction and lifted analytic error bound, then the sharp scale, two-scale differential algebra and Euler sectorial realization. Euler exercises the interfaces. A nonlinear irregular equation with independently established summability and computable Stokes data would test whether they add expressive power. The mathematical ingredients are established. A plausible project contribution is a checked bridge between finite algebra, internal evaluation and effective sectorial error certificates.

## Verification

Run `lake build Hyper.Asymptotics.EulerIntegral Hyper.AlgebraicTransfer` with the pinned Lean and Mathlib. The new modules print the axiom dependencies of the finite minimum and kernel identity, cutoff infinitude and cast, internal least term, analytic remainder, and finite and internal error bounds. Each uses only propext, Classical.choice and Quot.sound. A separate axiom audit returned the same dependencies for EventualValue.toGerm, HyperAlgebraic.inv_mem, HyperAlgebraic.nthRoot_pow, HyperAlgebraic.lt_iff_eventually, AlgebraicTransfer.transfer and AlgebraicOrder.IsO.mul.
