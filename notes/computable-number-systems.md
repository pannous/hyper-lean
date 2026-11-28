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
- The principled axiom to assume is **Schanuel's conjecture**, not just "π, e
  algebraically independent": Schanuel implies that independence (apply it to 1, iπ) and
  also gives Richardson's decision procedure for all exp-log constants. A counterexample
  would be big mathematical news, and finding one is exactly the event that "fixes the
  theory".
- `PiEFieldDomain.lean`'s no-zero-divisors proof needs no axiom at all. The axiom is only
  needed to claim that the formal field embeds faithfully into ℝ.
