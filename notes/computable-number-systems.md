# Computable number systems between ℚ and ℝ (prior art)

Which existing system fits a decidable coefficient field containing π and e?

| System | Contains π, e? | `=` / `<` decidable? | Notes |
|---|---|---|---|
| Real algebraic numbers ℚ̄∩ℝ | no | yes (Tarski, real-closed) | fully constructive, mature (CAD, Sturm) |
| Computable reals (Turing, Bishop, Boehm's CR, iRRAM, Marshall) | yes | **no**; `≠` only semi-decidable | arithmetic works, comparison may never finish |
| Periods (Kontsevich–Zagier 2001) | π yes, e conjecturally **no** | conjecturally (period conjecture) | countable ring |
| Elementary / exp-log constants (Chow 1999 "closed-form numbers") | yes | Richardson 1997: zero test **decidable if Schanuel's conjecture holds** | adding sin of arbitrary args → undecidable (Richardson's theorem 1968) |
| Calcium / FLINT `ca` (F. Johansson 2020) | yes | answers `true/false/unknown` | elements of ℚ(a₁…aₙ) modulo an ideal of *proved* relations; Arb enclosures prove ≠, integer-relation search + proofs for = |
| Levi-Civita field | coefficients ℝ | over computable coefficients: yes for finite truncations | real-closed, has infinitesimals, used for automatic differentiation (Berz, COSY INFINITY); our `HyperList` is its finite fragment |

## Takeaways for this project
- Our `PiEField` (free generators π, e + numeric interval order) is the same design as
  Calcium's ℚ(a₁…aₙ): formal field, relations only when proved.
- **Schanuel's conjecture** implies algebraic independence of π and e (apply it to
  1, iπ) and also gives Richardson's decision procedure for exp-log constants.
  An external Lean proof is available as of December 2026; our local independence
  declaration remains an axiom until the proof is integrated, as detailed below.
- `PiEFieldDomain.lean`'s no-zero-divisors proof needs no axiom at all. The axiom is only
  needed to claim that the formal field embeds faithfully into ℝ.

## External Lean proof (checked 2026-12-14)

OpenAI's [December 2026 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)
contains Schanuel's theorem and the more directly useful
[`OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean).
[Andrew Sutherland's verification report](https://math.mit.edu/~drew/schanuel/)
lists successful independent checks of both statements and only the standard
Lean axioms. These checks are reported by that source, not rerun in Hyper.

A GitHub citation documents provenance. A Lake dependency plus a Lean `import`
makes the actual proof available. The dependency configuration would be:

```toml
[[require]]
name = "OAI"
git = { url = "https://github.com/openai/math.git", subDir = "lean" }
rev = "0a7d702ba75db81ba09de7600adeefcd637588c1"
```

The intended proof import is:

```lean
import OAI.NumberTheory.Transcendence.Exponential.EulerPi
```

This is an integration recipe, not an installed or locally tested dependency.
The release and Hyper currently both use Lean 4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The external package still brings a
substantial proof dependency graph. Its `ComparatorChallenges` files contain
statement placeholders; import the solution module above.

Replacing `pi_e_algebraically_independent` also requires a Lean proof connecting
ordinary polynomial independence to injectivity of `realValue` on rational
Laurent exponents. For each finite support, clear the exponent denominators and
use algebraic independence of the corresponding positive roots of π and e.
After integration, audit `fractionToReal_injective` with `#print axioms`.
The separate `polynomialSign_correct` assumption is not discharged by citing Schanuel.

For a paper theorem without an imported Lean proof, retain an explicitly
documented axiom or pass the statement as a hypothesis. Lean has no built-in
category that turns a citation into a checked theorem. See the
[Lean axiom reference](https://lean-lang.org/doc/reference/latest/Axioms/) and
[Lake dependency reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
