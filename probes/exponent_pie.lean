import Hyper.CoefficientBackend
/-! Probe: hyperreals with exponents in 𝔽 = ℚ(π,e), standalone (see notes/exponent-field.md).
A term `(c, q)` is `c·ω^q`. Canonical form: exponents strictly decreasing, no zero coefficients. -/

open CoefficientBackend (Active pi e)

namespace ExponentPiE

abbrev K := Active
abbrev Poly := List (K × K)

/-- Insert one term, keeping exponents strictly decreasing and dropping zeros. -/
def insertTerm : K × K → Poly → Poly
  | t, [] => if t.1 = 0 then [] else [t]
  | t, s :: rest =>
    if t.2 = s.2 then (if t.1 + s.1 = 0 then rest else (t.1 + s.1, s.2) :: rest)
    else if s.2 < t.2 then (if t.1 = 0 then s :: rest else t :: s :: rest)
    else s :: insertTerm t rest

def normalize (xs : Poly) : Poly := xs.foldr insertTerm []

def add (x y : Poly) : Poly := normalize (x ++ y)
def neg (x : Poly) : Poly := x.map fun t => (-t.1, t.2)
def mul (x y : Poly) : Poly := normalize (x.flatMap fun s => y.map fun t => (s.1 * t.1, s.2 + t.2))
def leadSign (x : Poly) : Ordering :=
  match normalize x with
  | [] => .eq
  | (c, _) :: _ => compare c 0

def lt (x y : Poly) : Bool := leadSign (add x (neg y)) == .lt

def ω (q : K) : Poly := [(1, q)]
def ε (q : K) : Poly := [(1, -q)]
def one : Poly := [(1, 0)]

-- gauging with transcendental exponents
example : mul (ω pi) (ε pi) = one := by native_decide
example : mul (ω e) (ε e) = one := by native_decide
example : mul (ω pi) (ω e) = ω (pi + e) := by native_decide
-- order between transcendental and rational orders: ω³ < ω^π < ω⁴, ε^π < ε³
example : lt (ω 3) (ω pi) = true := by native_decide
example : lt (ω pi) (ω 4) = true := by native_decide
example : lt (ε pi) (ε 3) = true := by native_decide
-- e < π, so ω^e is a lower order than ω^π however large its coefficient
example : lt (mul [(1000000, 0)] (ω e)) (ω pi) = true := by native_decide
-- polynomial identity: (ω^π + 1)(ω^π − 1) = ω^(2π) − 1
example : mul (add (ω pi) one) (add (ω pi) (neg one)) = add (ω (2 * pi)) (neg one) := by
  native_decide
-- close exponents: π − e ≈ 0.42 vs 0.4 and 0.43
example : lt (ω (2/5)) (ω (pi - e)) = true := by native_decide
example : lt (ω (pi - e)) (ω (43/100)) = true := by native_decide

end ExponentPiE
