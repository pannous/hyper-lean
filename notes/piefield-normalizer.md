# `Hyper/PiEField.lean`: from a disconnected axiom to a working normalizer  

Written 2026-08-26. Records two fixes made to `Hyper/PiEField.lean` in the  
same session: replacing an unsound "shortcut" axiom with a real normalizer,  
and a genuine bug found and fixed along the way.  

## The starting point: `axiom ratFunField : Field RatFun`  

An earlier version represented `ℚ(π,e)` as a bare AST (`RatFun`: `rat`,  
`piAtom`, `eAtom`, `add`, `neg`, `mul`, `inv`) with no normalizer, and  
asserted `axiom ratFunField : Field RatFun` as a "we'll prove it's a field  
later" shortcut. Investigated directly rather than just reading it:  

- The axiom is **not** logically inconsistent by itself — some field  
  structure provably exists on any countably-infinite set (`RatFun` is one),  
  so the bare existence claim is true.  
- But it's **disconnected** from the actual executable operations: nothing  
  ties the axiom's abstract field structure to the concrete  
  `RatFun.add`/`RatFun.mul` constructors `GHyper RatFun`/`#eval`/etc. all use.  
  Confirmed concretely: `#eval (pi * pi⁻¹ : RatFun) == 1` and  
  `#eval (pi + e : RatFun) == (e + pi : RatFun)` both evaluate to `false`,  
  despite the `Field` instance being in scope — trying to invoke  
  `mul_comm pi e` even produces a type mismatch, because it resolves against  
  a *different* `Mul` instance than plain `*` does (a genuine diamond).  
- Separately, `axiom pi_e_algebraicIndependent : AlgebraicIndependent ℚ  
  piEReal` asserted a real open problem in number theory (whether π and e  
  are algebraically independent — nobody knows) as an established fact.  
  Contradicts the principle from `Hyper/PiEField.lean`'s own header on why  
  free/independent generators are the only honest default.  

Net effect: the axiom *looked* rigorous (a `Field` instance is a strong,  
specific claim) while providing zero actual guarantees about the values the  
rest of the code computes with — worse than an honestly-scoped partial  
implementation, because it hides the gap instead of documenting it.  

## The fix: a real normalizer, no axioms needed  

`RatFun` is kept as a friendly surface syntax, but the actual arithmetic  
now happens by `normalize : RatFun → PiEField` — evaluating the AST in the  
already-sound `PiEField` (a Laurent-monomial ring: canonical form via  
sort/merge/drop-zero, the same recipe used throughout `Hyper/`).  
`x ≈ y := normalize x = normalize y` becomes the correct equality (same  
shape as `Hyper.HyperList.HyperEq`). This makes the border cases that broke  
before genuinely true:  

```
example : (pi * pi⁻¹ : RatFun) ≈ 1 := by native_decide
example : (pi + e : RatFun) ≈ e + pi := by native_decide
```

The honest remaining limit is now *visible and checkable* rather than  
silently wrong: `PiEField.isMonomial` on the normalized form tells you  
whether `⁻¹` is trustworthy (exact only for single-term values — the same  
scope `R*`'s own `Inv` has). `(π+e)·(π+e)⁻¹ ≈ 1` is provably **false**  
through the normalizer, and the file says so directly rather than hiding it  
behind an axiom.  

`realEval : RatFun → ℝ` (interpreting the AST as actual real numbers,  
`piAtom ↦ Real.pi`, `eAtom ↦ Real.exp 1`) — a genuinely good idea from the  
earlier version — is kept, but as a plain structural-recursion `def`  
instead of an axiom asserting a `RingHom` exists: it's provably correct by  
construction, so there was no need to axiomatize it at all.  

## The bug found along the way: `Prod`'s order isn't lexicographic  

While testing the normalizer, `π + e` and `e + π` initially normalized to  
*different* raw term lists — a real bug, not a test artifact. Root cause:  
Mathlib's `Prod` order (`ℚ×ℚ ≤`) is componentwise (a partial order — `(0,1)`  
and `(1,0)` are simply incomparable under it, confirmed directly:  
`decide ((0,1) ≤ (1,0))` and the reverse are both `false`), not  
lexicographic. Every multi-exponent `myle` written this session  
(`PiEField`, and `Hyper/HyperQuadConstants.lean`, which has the same shape  
one level deeper) silently assumed lexicographic tuple order and used it as  
the `mergeSort` key — making sort order, and hence `simplify`'s canonical  
form, depend on input order. Fixed in both files with an explicit,  
fully-recursive `lexLE` comparator; verified `ε+π` and `π+ε` now normalize  
identically in `HyperQuadConstants.lean` too. `Hyper/HyperGeneric.lean` and  
`Hyper/HyperQuadField.lean` were never at risk — they only ever sort by a  
single `ℚ` exponent, which has a genuine total order.  

## A claim walked back: "no natural order on π/e coefficients"  

When asked whether `GHyper PiEField` could stand in for `HyperList.lean`'s  
`𝔽` everywhere, said there's "no principled answer to whether π−e is  
positive." That's wrong, and worth recording precisely why, since it  
conflates two genuinely different questions:  

- **Comparing the actual sizes of two *specific* known transcendentals**  
  (`e` vs `π`) is elementary — `e ≈ 2.71828 < π ≈ 3.14159`, provable from  
  rational bounds Mathlib already has as theorems  
  (`Real.pi_gt_d6`/`pi_lt_d6`, `Real.exp_one_gt_d9`/`exp_one_lt_d9`), not  
  axioms. Not open at all.  
- **Whether π and e are *algebraically related*** (e.g. does `π² = e³`?) —  
  *that's* the genuinely open one, and it's what "no assumed relation"  
  in this file's header is actually about.  

The `lexLE` comparator built earlier for canonical form doesn't help here  
either way — it orders a monomial's *own* exponents for sorting one  
expression, not the relative size of two different values.  

`PiEField.numericSign` (added after this correction) resolves the  
non-conflated question directly: interval arithmetic on rational bounds for  
π and e, each checked against the real Mathlib theorems above, decides the  
sign of any degree-≤1 combination exactly (`numericSign (eGen - piGen) =  
some .lt`, i.e. `e < π`, `native_decide`-checked). It returns `none` — not  
a guess — for degree ≥2 (products/powers), which is precisely where the  
genuinely open algebraic-independence-adjacent questions live.  

## No zero divisors, lawful fraction field (2026-11-28)  

- `Hyper/PiEFieldDomain.lean`: `toAlg : PiEField → ℚ[ℚ×ℚ]` (Mathlib group algebra, a domain).  
  Proved without axioms: `toAlg` commutes with `simplify/+/-/*`; `simplify` output is canonical  
  (strictly descending `toLex` keys, nonzero coefficients); canonical lists are determined by their  
  coefficients (`canonical_ext`). Hence `simplify x = simplify y ↔ toAlg x = toAlg y`, idempotence,  
  and `x*y = 0 → x = 0 ∨ y = 0`.  
- `Hyper/ComputableFractionAttempt.lean`: all former axioms (9) and `sorry`s (16) replaced. Trick:  
  `denote : Fraction → FractionRing ℚ[ℚ×ℚ]` is injective and homomorphic, so every field law is  
  `apply denote_injective; simp; ring`. Operations stay executable: `(pi+e)⁻¹*(pi+e) = 1` by  
  `native_decide`, and also by `mul_inv_cancel₀`.  
- Algebraic independence of π, e is NOT needed for any of this (the generators are formal).  
  It is needed only for the map into ℝ: `Hyper/PiEFieldIndependence.lean` proves  
  `pi_e_algebraically_independent : Function.Injective realValue` from the axiom `schanuel` (monomials π^a·e^b with  
  a, b ∈ ℚ via `rpow`), giving `fractionToReal` (injective field hom, `pi ↦ π`, `e ↦ exp 1`) and a  
  `LinearOrder Fraction`. If refuted, only that file breaks; the fix is a quotient by the relation ideal.  
- Pitfall found twice: a local `OfNat T n` instance shadows `Zero`/`Field` numerals.  
  `(0 : PiEField)` was `[(0,0,0)]`, so `π - π = 0` was false; `OfNat Fraction n` clashed with the  
  `Field` zero. Fixed in both places.  

## 𝔽 = ℚ(π,e) is the active backend (2026-11-28, branch pie-backend)  

- `CoefficientBackend.Active := PiE` (`ComputableFractionAttempt.Fraction`), plus `CoefficientBackend.toReal`  
  (order-embedding ring hom into ℝ), used by `HyperListBridge` to read coefficients.  
- `Fraction` needed: direct `NatCast/IntCast/RatCast` (Mathlib's default unary `Nat` cast overflowed the  
  stack at `3628800`), `CharZero ExactG`, a real `ToString` (via `implemented_by` + `Quot.unquot`, display only).  
- Typical migration fixes: exponents are `ℰ = ℚ`, never `𝔽` (`List (𝔽 × ℰ)`, `(k : ℰ)`); coefficient  
  parameters become `𝔽` (areas like `π·r²` are now expressible); `change` to a ℚ-reduced form fails because  
  `1 : Fraction` is a quotient — rewrite with `monomial_of_ne` instead; `c^2` may surface as `npowRec`.  
- Consequence: every theorem using the `R*` order now depends on `schanuel` (through `pi_e_algebraically_independent`) and  
  `polynomialSign_correct` (coefficient order = ℚ(π,e) order).  
- Order axioms in `ComputablePiEOrder`: 8 → 2. The old fallback sign for rational exponents was wrong  
  (`2 − π^(1/2)` came out negative); exponents now get bisection root bounds.  

## Field of fractions of R* (2026-11-28)  
`Hyper/ExactFraction.lean` builds an executable, proved `Field` of fractions from any canonical  
carrier `P` with a faithful semantics into a domain. Pitfall: the semantics (into a Mathlib  
`Finsupp` algebra) is noncomputable, and so are `D`'s instances; if `Frac` were indexed by the  
semantics structure, every executable op would take it as runtime data and fail to compile.  
Fix: the semantics only appears inside the `Prop` classes `Faithful P` / `OrderFaithful P sign`,  
unpacked in proofs with `Faithful.elim`. The order is *defined* by the executable sign  
(`a ≤ b ↔ sign (a-b) ≠ .gt`) and proved to be the order of the target field.  
`Hyper/HyperFraction.lean` instantiates it for canonical `R*` (semantics `interpret` into  
`𝔽[ℚ]`, sign `leadSign` certified against `HyperAlgebraic.Number`). `(ε+ω)⁻¹*(ε+ω) = 1`  
is a `native_decide` fact; the instance uses only the two ℚ(π,e) axioms. Macro gotcha: a  
`macro` body `(tac; refine f fun S => ?_; tac)` misparses — use newline-separated tactics.  

Both fields now share the construction: `ComputableFractionAttempt.Fraction := ExactFraction.Frac PolyNF`  
(semantics `toGroupAlgebra`, order `OrderedSemantics` into ℝ from the two axioms) and  
`HyperReal := ExactFraction.Frac Canonical`. The raw-list `Field R*` and `axiom eq_of_simplify_eq` are deleted;  
`R*` keeps executable `+ - * ^ ℚ•`, with `=` meaning structural list equality.  

Why the noncomputable semantics does not weaken the executable field: `notes/computable-vs-noncomputable.md`.  
