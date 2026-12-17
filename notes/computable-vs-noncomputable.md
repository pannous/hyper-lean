# Why the `noncomputable` definitions are harmless  

## What a hyperreal is in memory  
`R* = List (𝔽 × ℰ)`. Each pair `(c, q)` is one term `c·ω^q`:  

- `q < 0` are the ε orders: `(c, -1)` is `c·ε`, `(c, -2)` is `c·ε²`  
- `q = 0` is the real part  
- `q > 0` are the ω orders  
- exponents are rational, so `ε^(1/2)` is allowed  

The coefficient `c` is not an arbitrary real. It lives in 𝔽 = ℚ(π,e): the  
exact numbers built from rationals, π and e with `+ − × ÷`. An arbitrary real  
cannot be stored or compared in finite time.  

`HyperReal` (`Hyper/HyperFraction.lean`) is the field of fractions of these  
lists: a pair `num/den` of canonical lists.  

## Two layers  
| Layer | What it is | Computable? |  
|---|---|---|  
| Implementation | canonical lists; `+ * ⁻¹`; `=`; `<` via `leadSign` (sign of the leading term) | yes, this is what runs |  
| Specification | `sem` / `semantics` into Mathlib's Laurent algebra; `toHahn` / `ordered` into Mathlib's Hahn series `Lex (HahnSeries 𝔽 ℰ)` (order certificate); `HyperListBridge.toNumber` into the algebraic hyperreals `HyperAlgebraic.Number` for rational exponents; `realValue` / `fractionToReal` for 𝔽 into ℝ | no |  

The specification layer is *what the numbers mean*. It is noncomputable only  
because Mathlib builds those objects classically: `Finsupp` algebras use  
classical choice, and real numbers are equivalence classes of sequences.  
Nothing ever executes them. They exist so theorems can say "the list  
arithmetic agrees with real mathematics".  

## Why that is enough  
The proofs establish, for the specification map:  

1. **injective**: different canonical lists mean different numbers;  
2. **homomorphic**: it respects `0 1 + * − ⁻¹` and the order.  

From that, every field law and order law is pulled back from Mathlib, where it  
is already proved. The result is executable list code with a guarantee that it  
computes the right mathematical object. It is the usual split between  
specification and implementation, except that the agreement is a theorem.  

## Lean enforces the separation  
In `Hyper/ExactFraction.lean` the semantics appears only inside a `Prop`  
(`Faithful`, `OrderFaithful`). Proofs are erased before code generation, so  
noncomputable data cannot reach the runtime path. If it did, Lean would refuse  
to compile ("depends on noncomputable"). That error actually happened in the  
first version, where `Frac` took the semantics as a data parameter.  
`native_decide` examples such as `(ε+ω)⁻¹ * (ε+ω) = 1` run the compiled code,  
so the executable path is exercised as well.  

## What is actually trusted  
- The two axioms behind 𝔽:  
  - `schanuel` (Hyper/Schanuel.lean, Schanuel's theorem, proven Dec 2026, not yet in Mathlib), from which  
    `pi_e_algebraically_independent` is proven  
  - `polynomialSign_correct` (the interval sign refinement returns the true sign)  
- For `native_decide` results: Lean's compiler (axiom `Lean.ofReduceBool`).  

`noncomputable` adds no trust of its own: those definitions are fully proved,  
just never run. Check with `#print axioms`, for example the last line of  
`Hyper/HyperFraction.lean`.  
