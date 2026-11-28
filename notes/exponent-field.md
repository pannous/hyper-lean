# Exponents in 𝔽 = ℚ(π,e) (done, 2026-11-29)

Goal: terms `c·ω^q` with `q ∈ ℚ(π,e)`, e.g. `ω^π`, `ε^e`, `ε^(π-3)`.

## What carries over unchanged
- Storage and arithmetic: a product of terms adds exponents, so 𝔽's executable `+` suffices.
- Canonical form: `simplify` sorts and merges by exponent, and needs decidable `=` and `<` on
  exponents. 𝔽 has both, and both are executable.
- The fraction field: `AddMonoidAlgebra 𝔽 Γ` is a domain for any linearly ordered,
  torsion-free exponent group Γ, so `ExactFraction` builds the field exactly as now.
- Leading-term order: `leadSign` (the sign of the highest-order term) remains the right order.

## What breaks: the order certificate
Today the sign of `leadSign` is certified in `HyperAlgebraic.Number`, the field of
*algebraic* germs. `ω^(p/q)` is algebraic (a root of `Y^q − ω^p`), but `ω^π` is
transcendental over ℝ(ω), so `HyperListBridge.termValue_mem` fails. It needs a different
ordered target. Options:
1. **Algebraic (recommended)**: order `AddMonoidAlgebra 𝔽 Γ` directly by the sign of the
   leading coefficient. This is lexicographic order over an ordered group. Leading terms
   multiply, so it is an ordered domain, and `ExactFraction`'s order is generalized to accept
   an ordered domain instead of an ordered field. No germs, no reals.
2. Germs `s ↦ Σ κ(c)·s^κ(q)` with real exponents: the dominant-term argument
   (`eventually_sign_listValue`) generalizes, but the target must be an ordered field of
   germs (a Hardy field), and Mathlib has none.
3. Mathlib's `HahnSeries`: a field, but noncomputable and with no order instance
   (see `notes/hahn-series-tradeoff.md`).

## Cost
- Make the exponent type a parameter `Γ` of `HyperList` (ℚ stays the default). Most proofs
  only use ordered-group facts, but some use `norm_num` on exponents.
- Exponent comparisons become π/e interval refinements: slower, but rarely needed.
- No new axioms: exponent signs use the same `polynomialSign_correct`.
- The bridge to `HyperAlgebraic.Number` (roots, transfer principle) stays valid only for `Γ = ℚ`.

## Probe results (2026-11-29)
- `probes/exponent_pie.lean`: standalone executable model with exponents in 𝔽. All checks pass
  by `native_decide`: `ω^π·ε^π = 1`, `ω^π·ω^e = ω^(π+e)`, `ω³ < ω^π < ω⁴`, `ε^π < ε³`,
  `10⁶·ω^e < ω^π`, `(ω^π+1)(ω^π−1) = ω^(2π)−1`, and `ω^0.4 < ω^(π−e) < ω^0.43`. The whole
  file, import loading included, takes about 25 s.
- Breakage from switching `notation "ℰ" => 𝔽` in `Hyper/HyperList.lean`
  (patch: `probes/exponent_pie_switch.patch`):
  - `HyperList.lean`: **0 errors**. Every proof and `native_decide` example survives.
  - `HyperListSemantics.lean`: 5 errors, all hard-coded `ℚ` where `ℰ` was meant; fixed in the
    patch with three `ℚ → ℰ` substitutions.
  - `AlgebraicProbability.lean`: 3 errors, same kind (`Count.order : ℚ`).
  - `HyperListBridge.lean`: 19 errors, the expected real obstacle: real-exponent `rpow`
    reading and membership in the algebraic germs. `HyperFraction`'s order depends on it.
- Conclusion: arithmetic, canonical form and the fraction field are almost free; the only real
  work is the order certificate (option 1 above, the algebraic leading-coefficient order).

## Switched (2026-11-29)
- `Hyper/HyperList.lean`: `notation "ℰ" => 𝔽`. Terms `c·ω^q` with `q ∈ ℚ(π,e)`.
- Order certificate: Mathlib's `Lex (HahnSeries 𝔽 ℰ)` (index = −exponent, the ε-order) *is* an ordered
  field (`Mathlib.RingTheory.HahnSeries.Lex` + `Summable`), so option 3's "no order instance" was
  outdated. `HyperFraction.toHahn : Laurent →+* Hahn` is injective and
  `leadSign_correct : leadSign a.terms = compare (toHahn (sem a)) 0`, so `HyperReal` stays a proved
  strict ordered field with only the two π/e trust axioms.
- `HyperListBridge` (germs, roots, transfer) is kept as the rational special case: every theorem takes
  `IsRational x` (all exponents with nonzero coefficient are in ℚ), closed under `+ − *` and `simplify`;
  `ofRationalTerms` builds such lists. `ω^π` has no germ reading there.
- Display: `ω^π`, `ε^(1/2)`, `√`-free; exponents in (−1,1) no longer print as `0`.
