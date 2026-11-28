# Exponents in 𝔽 = ℚ(π,e)? (feasibility, 2026-11-29)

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
