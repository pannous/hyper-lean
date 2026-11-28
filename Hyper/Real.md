Reels are uncomputable, therefore we need a workaround/trade-off compromise:

The idea: π and e are treated as plain symbols, and an equation between them counts as true only once someone has proved it as a theorem about the real numbers.

**Start with no relations.** Take two formal symbols `x` (standing for π) and `y` (standing for e). Compute with them as polynomials and fractions: `x·y`, `x² − 3y`, `1/(x+y)`. Two expressions are equal only if they are equal as formal fractions. That is ℚ(x,y), which is what `PiEField` is today.

**A relation** is a polynomial identity that the real values are known to satisfy. For π and e alone, none is known. Relations appear as soon as you add more generators. Say you add `s` for √2: the theorem (√2)² = 2 gives the relation `s² − 2 = 0`. The field becomes ℚ(x,y,s) modulo that relation, so `s·s` simplifies to `2`. If you add `z` for ζ(2), Euler's theorem ζ(2) = π²/6 gives `z − x²/6 = 0`, and from then on `z` and `x²/6` are equal. If you add `c` for e^π, nothing is known linking it to π and e, so it stays a free symbol.

In general the system keeps a set of proved relations (an ideal I), and the numbers are fractions of polynomials in the generators modulo I. "Adds relations only once proved" means that set only grows when a theorem justifies it. Nothing is assumed in advance.

**The risk.** If some relation P(π,e) = 0 is true but unproved, the formal system thinks P(π,e) ≠ 0. That is wrong, and it would let us "prove" false things about the reals. This is exactly what the independence axiom asserts can't happen.

**How Calcium avoids that risk.** It doesn't take "formally nonzero" as an answer. Before saying P(π,e) ≠ 0, it evaluates P(π,e) with rigorous interval arithmetic until the interval excludes 0.
- If the value really is nonzero, this always finishes, so the "≠" is proved and not assumed.
- If the value really is zero, the interval never excludes 0. Then only a proved relation can settle it, and failing that the answer is "unknown".

**The consequence for us.** Every concrete expression that really is nonzero can be certified nonzero by numerics, without any axiom. The independence axiom (or Schanuel's conjecture) is only needed for general statements like "∀ P ≠ 0, P(π,e) ≠ 0", and to rule out the "unknown" case. Our `numericSign` is this same mechanism, so far only for degree ≤ 1. With tighter rational bounds on π and e it extends to any concrete polynomial.


Capability	 	Calcium / FLINT	Lean / Hex
Exact algebraic numbers \(\overline{\mathbb Q}\)	Yes	Yes
Number field extensions	Yes	Yes
Minimal polynomial computation	Yes	Yes
Polynomial factorization	Yes	Yes
LLL lattice reduction	Yes	Yes
Symbolic transcendental arithmetic	Yes	No general equivalent found
Automatic transcendental identity testing	Partial	Limited tactics
Kernel-verifiable mathematical proofs	No	Yes

Example using Hex:
import Hex
open Hex

def s2 : AlgebraicNumber := ZPoly.rootNear #p[-2, 0, 1] 1.4
def s3 : AlgebraicNumber := ZPoly.rootNear #p[-3, 0, 1] 1.7

#guard (s2 + s3).p = #p[1, 0, -10, 0, 1]
#guard (s2 + s3)⁻¹ == s3 - s2


The interesting missing component is Calcium's representation of transcendental extensions:
\[
\mathbb Q(x_1,\ldots,x_n)
\cong \operatorname{Frac}\bigl(\mathbb Q[X_1,\ldots,X_n]/I\bigr)
\]
