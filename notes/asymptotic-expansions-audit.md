# Divergent asymptotics in hyper-lean

Audit base: `595f2d4f55d5f537f97e2e9fee7d9c3db75238c7`.
Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Use the positive-infinity parameter $s=1/\varepsilon$ throughout.

## Existing code and its boundary

| File | Reuse | Boundary |
|---|---|---|
| `Hyper/OrderedRational.lean`, `Hyper/EventualValue.lean` | Ordered `RatFunc ℝ`, `valueAt`, `toGerm` and eventual comparisons. Fixed rational/Laurent expressions already have a semantics at $s\to+\infty$. | A rational function has a convergent Laurent expansion near infinity after factoring out its leading power. The carrier cannot contain a generic factorial expansion as its Laurent series. |
| `Hyper/HyperAlgebraic.lean` | `Germs`, `Number`, `ofBase`, `omega`, `epsilon`, `coe_rep`, and `lt_iff_eventually`. `Number` consists of eventually continuous algebraic real germs over `RatFunc ℝ`. | No integer sort, hyperfinite family, or general exponential operation. Algebraic branches near infinity have convergent local Puiseux expansions. Germs of arbitrary functions form a ring with eventual partial order. For example, the indicator of integer arguments and its complement are nonzero zero divisors. Keep arbitrary germs outside the ordered field. |
| `Hyper/AlgebraicTransfer.lean` | `Term`, `Formula`, `eventually_decided`, and `transfer` for the existing quantifier-free ordered-field language with square root. | No natural-number quantifiers, factorial, arbitrary real functions, or variable-length sums in this language. |
| `Hyper/HyperListFoundation.lean`, `Hyper/HyperListSemantics.lean`, `Hyper/HyperListBridge.lean` | Integer-exponent `Terms`/`Exact` path, rational-exponent `interpret` and `toNumber`, with `coe_toNumber` and leading-term order. For each fixed rational-coefficient cutoff, construct the list of `(a n, -(n : ℚ))` and prove its evaluation agrees eventually with `partialSum`. | Every Lean list has a standard natural length. For a family of lists indexed by $s$, evaluate pointwise before taking the germ. The result can lie outside `Number`. Use the semantic lemmas, with an axiom audit. |
| `Hyper/HyperList.lean`, `Hyper/HyperTranscendental.lean`, `Hyper/HyperApproxInv.lean` | Executable finite syntax and experiments. `hexp`, `hsin`, `hcos`, and `approxInv` are fixed finite approximants. | The legacy field uses `eq_of_simplify_eq` on raw lists and has a `sorry` in `mul_inv_cancel`. Use neither for proofs here. Finite Taylor polynomials supply no general remainder certificate. In particular they do not model $e^{-s}$ for large $s$. |
| `Hyper/theory/HyperHahn.lean` | `HahnSeries.single`, coefficient proofs, ring operations and a genuine Hahn field. | The demo puts epsilon at exponent −1. Adopt exponent +1 for epsilon in any support/order-based model. Otherwise the inverse-power expansion has a descending exponent support. The file demonstrates formal field operations. |
| `Hyper/HyperIntegral.lean`, `Hyper/ContextIntegral.lean` | Existing cell/partition integration is useful for the project's algebraic content theory. | The Euler example below is an improper real integral with a uniform analytic error estimate. Use Mathlib's Lebesgue integral and Gamma theory for it. |

### A formal obstruction worth proving

A nonzero power-flat germ cannot be in `Number`. Given a nonzero polynomial
relation for such a germ $g$, clear rational-function denominators, discard the
zero coefficients, and divide eventually by $g^j$, where $j$ is the least
nonzero coefficient index. This uses eventual nonvanishing of nonzero algebraic
germs. Divide the resulting relation by $s^d$, where $d$ is the degree of the
coefficient at $j$. That coefficient tends to its nonzero leading
coefficient. Each other term tends to zero since its coefficient has finite
polynomial growth and its factor contains a positive power of $g$. Take
limits for a contradiction. For $e^{-s}$ eventual nonvanishing also follows
directly from positivity. This argument avoids formalizing the Puiseux theorem.

## Comparison with existing work

| Source | Available | Reuse here |
|---|---|---|
| [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib) | `Asymptotics.IsLittleO` / `IsBigO`, `PowerSeries.mk`, real exponential domination, Gamma integrals, Stirling equivalence, and complex exponential comparison filters. | Use for the analytic contract, arbitrary formal coefficients, moment integrals, and rate proofs. |
| [Mathlib hyperreals](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Hyperreal.html) and `Mathlib/ModelTheory/Ultraproducts.lean` | `Hyperreal` is `Germ (hyperfilter ℕ) ℝ`. General Łoś machinery is available. The specialized hyperreal transfer integration is listed as a TODO. | Reuse the same ultrafilter for Nat and Real. `Germ.map₂` and pointwise theorems suffice for this example. No saturation or custom first-order encoding is needed. |
| [Mathlib Hahn summability](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/HahnSeries/Summable.html) and pinned `HEval`, `PowerSeries`, `Lex`, `Valuation` | Well-founded support, convolution, valuation and formal summability. `PowerSeries.heval` substitutes a Hahn series of positive order. | Use for symbolic sectors. Formal Hahn summability controls coefficient fibers, and permits factorial coefficients independently of their analytic growth. |
| [Mathlib multiseries](https://leanprover.github.io/hex/docs/Mathlib/Tactic/ComputeAsymptotics/Multiseries/Defs.html) and [Isabelle/HOL Real Asymptotics](https://isa-afp.org/browser_info/current/HOL/HOL-Analysis/HOL-Real_Asymp/Multiseries_Expansion.html) | Nested lazy series over finite asymptotic bases, with an attached function and proof predicates in Mathlib such as `Sorted` and `Approximates`. [Eberl's verified algorithm](https://pruvisto.org/pubs/real_asymp.html) covers limits and expansions for elementary expressions. | Reuse basis and majorization ideas for finite power–exponential hierarchies. The inspected APIs target asymptotic expansions and leading terms. A uniform error bound at an increasing cutoff requires additional data. |
| [Aschenbrenner–van den Dries–van der Hoeven](https://arxiv.org/abs/1509.02588) | Mathematical construction and theory of logarithmic-exponential transseries and H-fields. | Reference for a later full field. The inspected Lean and Isabelle libraries provide ingredients and restricted multiseries. No complete formalization of this field or reusable hyperasymptotic remainder package was identified in the sources checked. |
| [DLMF §2.11](https://dlmf.nist.gov/2.11), [§6.12](https://dlmf.nist.gov/6.12) | Least-term estimates, re-expansion of remainders, and Stokes phenomena for specific analytic functions. | Validation targets once real-axis Euler truncation is proved. Sectorial analytic continuation and Stokes data are separate obligations. |

## Implementation sequence

| File | Minimal implementation and acceptance criterion |
|---|---|
| `Hyper/AsymptoticTruncation.lean` (proof of concept) | Define `partialSum`, fixed-order `HasExpansion`, the Euler `PowerSeries ℝ`, least omitted term at integer parameter, the Stirling scale of that term, and the corresponding ultrafilter lifts. Prove flatness of $e^{-s}$ and invariance of the power expansion under its addition. |
| `Hyper/AsymptoticExpansion.lean` (extract when a second client needs it) | Add germ invariance by `IsLittleO.congr'`, coefficient uniqueness by least differing index, and a bridge lemma for fixed cutoffs using `HyperListBridge.coe_toNumber`. Prove fixed-order uniqueness by subtracting the two remainder estimates, cancelling the common prefix and dividing by the eventually positive scale. Add a separate `HasUniformRemainder` with one constant and threshold valid for all permitted orders. |
| `Hyper/EulerAsymptotics.lean` | Define the real integral below. Prove an all-orders signed remainder identity and uniform bound for $s>0$, derive `HasExpansion`, then use the existing Stirling estimate to bound the diagonal remainder. Add the floor cutoff on the real axis only when needed. |
| `Hyper/HyperfiniteTruncation.lean` (extract if reused) | Keep one `Germ.map₂` for the sum and lift all-orders pointwise bounds. Add a named `eulerTruncation := hyperSum eulerCoeff parameter cutoff` only if there is a consumer beyond the examples. For real representatives, map $s\mapsto \lfloor s\rfloor_\mathbb N$ pointwise. For alternate ultrafilters, parameterize by an ultrafilter refining cofinite. If a client needs to compare with `Number`, build the order-preserving sampling embedding described below. |
| `Hyper/AsymptoticScales.lean` | Start with the monomials `(a,k) ↦ fun s => Real.exp (-(a : ℝ) * s) * s ^ (-k)` for $a,k\in\mathbb Z$. Prove lexicographic dominance via `isLittleO_exp_neg_mul_rpow_atTop` and the power limit. Add the algebraic exclusion lemma above. Fixed finite sums with a unique nonzero dominant term have that leading asymptotic. |
| `Hyper/Transseries/TwoScale.lean` (after a client needs infinite sectors) | Use `HahnSeries (ℤ ×ₗ ℤ) ℝ` with valuation exponents $(a,k)$, or iterated Laurent series after establishing the desired identification. Use exponent $(0,1)$ for $s^{-1}$ and $(1,0)$ for $e^{-s}$. Embed `PowerSeries ℝ` via `heval`. Prove coefficient/finiteness conditions and order agreement for the finite monomial fragment. Keep analytic realization a relation with a specified summation or sector remainder contract. |
| `test.sh`, axiom probe (when promoting the prototype) | Build the explicit target before importing it. Check its exported theorems with `#print axioms`, admitting only `propext`, `Classical.choice`, `Quot.sound`. Add examples for $N=0$, $s=1$, the tied indices at integer $s$, and $f$ versus $f+c e^{-s}$. |

### Lean proof sketches and mathematical obligations

**Uniform analytic remainder.** For $s>0$, set
$$
 F(s)=\int_0^\infty\frac{e^{-t}}{1+t/s}\,dt,\quad
 R_N(s)=F(s)-\sum_{n<N}(-1)^n n!s^{-n}.
$$
Use induction on `N` for the pointwise identity
$(1+u)^{-1}=\sum_{n<N}(-u)^n+(-u)^N/(1+u)$ with $u=t/s\ge0$.
Prove integrability on `Set.Ioi 0` by domination by $e^{-t}t^N/s^N$.
Use `Real.Gamma_eq_integral` and `Real.Gamma_nat_eq_factorial` to identify the moments,
and interchange the **finite** sum with the integral. Obtain
$$
 (-1)^N R_N(s)=s^{-N}\int_0^\infty\frac{e^{-t}t^N}{1+t/s}\,dt,
 \qquad |R_N(s)|\le N!s^{-N}.
$$
All $N$, including zero, share constant 1 for every $s>0$. For fixed
order $n$, take $N=n+1$ and divide by $s^{-n}$ to get little-o.
In Lean, the core target is of the form

```lean
-- Proposed declarations, after defining eulerValue.
theorem euler_remainder (s : ℝ) (hs : 0 < s) (N : ℕ) :
    |eulerValue s - partialSum eulerCoeff s N| ≤ magnitude s N := by
  -- rw [euler_signed_remainder s hs N] after taking absolute values
  -- compare integrands using integral_mono_ae and the Gamma moment
```

**Diagonal and error optimality.** The ratio of consecutive magnitudes is
$(n+1)/s$. For real $s>0$, take $N=\lfloor s\rfloor$; at integer
$s=k>0$, both $k-1$ and $k$ minimize the magnitude. This minimizes
the displayed *bound*. An actual error minimizer is a different theorem.
For integer $k\to\infty$, `Stirling.factorial_isEquivalent_stirling`
gives $k!/k^k\sim\sqrt{2\pi k}\,e^{-k}$. Divide the equivalence by
$k^k$ and simplify $(k/e)^k/k^k=e^{-k}$ eventually. For a lower bound
at the same cutoff, normalize $e^{-t}t^k\,dt$ by $k!$ to a probability
measure with mean $k+1$. Jensen for the convex map $t\mapsto (1+t/k)^{-1}$
gives a ratio to the least term of at least $1/(2+1/k)$. Proving the
limit $1/2$ additionally uses concentration of $t/k$ (variance
$(k+1)/k^2$) and bounded continuity of the kernel. This gives matching
exponential order for this function if implemented.

**Hyperfinite lift.** Represent `Ω = [k ↦ (k : ℝ)]` and `K = [k ↦ k]`
with the same ultrafilter. The class of finite sums `[k ↦ partialSum a k k]`
is a hyperfinite sum in this model. Quotient induction on a competing index
`[m]` and `Germ.coe_le` reduce least-term comparison to the eventual
pointwise statement at $k>0$. Similarly, a bound uniform in $N$
instantiates at $N=k$ before quotienting. The implication
`∀ N, ∀ᶠ s, P s N` to `∀ᶠ s, P s (cut s)` is false in general:
$P(s,N)=(N<s)$ already fails on the integer diagonal. A standard-part
result alone would also erase an exponentially small error.

To connect the two models, restrict real representatives along
$k\mapsto(k:\mathbb R)$, then restrict the filter along
`hyperfilter ≤ atTop`. Eventual equality on the real axis implies equality
after both steps. On `Number`, `lt_iff_eventually` preserves strict order
under sampling, which also proves injectivity by trichotomy. The ring laws
come from pointwise restriction. This embedding gives meaning to existing
algebraic values in the hyperfinite model and can be added independently
of any transseries construction.

**Exponential sectors.** Prove the model-independent ambiguity
`HasExpansion f a → HasExpansion (fun s => f s + c * exp (-s)) a`
by little-o addition. A sector coefficient at $e^{-s}$ becomes
identifiable once a specific baseline $F_0$ is chosen and
$(f-F_0)e^s\to c$ is certified. Truncating the Euler series at its least
term leaves a remainder of order $\sqrt{s}e^{-s}$ on the integer diagonal.
To resolve a correction of order $e^{-s}$, use a baseline accurate to
$o(e^{-s})$, such as a chosen analytic sum or a certified re-expansion
of the remainder. For full log-exp transseries, separate further obligations
include an exp/log hierarchy, compatible monomial embeddings, strong
summability, differentiation and composition. Analytic realization and
Stokes jumps additionally need sectorial continuation, growth estimates,
and summation or boundary data. A Hahn field or an ultraproduct alone
supplies none of that analytic data.


## Verification

Run `lake build Hyper.AsymptoticTruncation` with the pinned toolchain.
The proof of concept imports Mathlib directly. Its analytic claims are
power flatness and the exponential scale of the least omitted term.
The uniform Euler integral remainder and two-scale Hahn construction
are implementation steps above.
