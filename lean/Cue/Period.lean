import Cue.Input

/-! Arithmetic in Sections 3.1, 4.4 and 5.3. All expressions in this
file are computable sparse polynomials. Their interpretation in the
Mathlib polynomial ring is supplied by Cue.Sparse. -/
namespace Cue.Period
open Cue.Poly Cue.Input

def e₀ := var 0
def e₁ := var 1
def e₂ := var 2
def e₃ := var 3
def k := var 4
def u := var 5
def A := 3*e₀ - 2*e₁ + e₂
def B := 3*e₃ - 2*u*e₂ + u^2*e₁
def E (p : Poly) := 3*e₀*diff 1 p + 2*e₁*diff 2 p + e₂*diff 3 p
def H (p : Poly) := e₁*diff 1 p + 2*e₂*diff 2 p + 3*e₃*diff 3 p
def F (p : Poly) := -(e₁*diff 0 p) - 2*e₂*diff 1 p - 3*e₃*diff 2 p
def disc := e₁^2*e₂^2 - 4*e₀*e₂^3 - 4*e₁^3*e₃ - 27*e₀^2*e₃^2 + 18*e₀*e₁*e₂*e₃

def a (v : Fields) := e₃*v.f
def b (v : Fields) := (-a v + A*v.g + e₀*(F A)*v.j).reduce
def c0 (v : Fields) := (A*v.h - H A*v.j).reduce
def c (v : Fields) := e₀*c0 v
def X (v : Fields) (p : Poly) := a v*E p + b v*H p + c v*F p
/-- X(A)/A. Tangency is proved for arbitrary input in Cue.Tangency. -/
def W (v : Fields) := (-2*a v + v.g*H A + e₀*v.h*F A).reduce
def T (v : Fields) := (3*b v + e₂*v.f - e₁*c0 v).reduce
def J (v : Fields) (weight : Poly) := (E (a v) + H (b v) + F (c v) + weight*b v).reduce

def R (v : Fields) := (J v 9 - (k+3)*T v + k*W v).reduce
def lhs (v : Fields) := B*R v + (k-5)*X v B
def d := (u-5)^2*(k+1)*(k+2)*(k-2)*(k-3)*(k-4)

/-- In the unscaled case, q₀=1, qᵢ₊₁ = B θ qᵢ + (k-i)(θ B)qᵢ.
For the flat period Qᵢ=2^i qᵢ at k=-1/2, so the two parameters are 2,-1. -/
def q (scale param : Poly) : Nat → Poly
  | 0 => 1
  | i+1 =>
    let prev := q scale param i
    (u*(scale*B*diff 5 prev + (param - scale*cn i)*diff 5 B*prev)).reduce

def weighted (scale param : Poly) (order : Nat) (op : List Poly) : Poly :=
  ((List.range (order+1)).map (fun i =>
    op[i]! * ((scale*B)^(order-i)*q scale param i))).foldl (· + ·) 0 |>.reduce

def Y := weighted 1 k 6 P
def rhs := d*Y

def dm := (k+2)*(2*k-1)*(k-1)*(k-2)*(k-3)
def dp := (u-5)^3*(k+1)*dm
def shiftLHS (v : Fields) (upward : Bool) :=
  let reg := if upward then J v 9 - (k+4)*T v + k*W v
             else J v 9 - (k+3)*T v + (k-1)*W v
  B*reg.reduce + (k-4)*X v B
def shiftDownRHS :=
  dm * (A*weighted 1 k 5 dn.tail - (9 : Poly)*dn[0]!*e₀*e₃*B^4)
def shiftUpRHS :=
  dp * ((9 : Poly)*e₀*e₃*weighted 1 k 5 up.tail - up[0]!*A*B^6)

/-- The five coefficients of (5.6), in increasing Euler degree. -/
def flatOp : List Poly := [
  6*u*(6*u^6 - 69*u^5 + 293*u^4 - 605*u^3 + 639*u^2 - 324*u + 54),
  4*u*(24*u^6 - 300*u^5 + 1381*u^4 - 3100*u^3 + 3609*u^2 - 2079*u + 432),
  u*(88*u^6 - 1246*u^5 + 6461*u^4 - 16322*u^3 + 21648*u^2 - 14436*u + 3699),
  2*u*(u-1)*(2*u-3)*(8*u^4 - 115*u^3 + 533*u^2 - 987*u + 657),
  (u-9)*(u-4)*(u-3)*(u-1)^2*(2*u-3)^2 ]
def flatLHS (v : Fields) := B*(2*J v 3 - T v - 3*W v) - 7*X v B
def flatRHS := 5*A*weighted 2 (-1) 4 flatOp

/-- Degree-11 reversal in the last variable (u on input, s on output). -/
def reverse11 (p : Poly) : Poly :=
  ⟨p.terms.map (fun (m,n) => ({m with u := 11 - m.u},n))⟩

def gaugeCoeff (j : Nat) : Poly :=
  ((List.range 7).drop j).foldl (fun v i => v +
    reverse11 P[i]! * cn (Nat.choose i j) * (-1)^j * (2*k)^(i-j)) 0

def apparent :=
    (1152*k^2 + 4176*k + 3744)*u^5 +
    (768*k^4 + 5184*k^3 + 10860*k^2 + 9432*k + 3483)*u^4 +
    (-896*k^4 - 4784*k^3 - 5668*k^2 + 56*k + 423)*u^3 +
    (48*k^4 + 872*k^3 + 1244*k^2 - 446*k - 110)*u^2 +
    (96*k^4 - 160*k^3 - 364*k^2 + 316*k - 53)*u -
    (2*k-1)^2*(4*k^2-6*k-1)

/-- Here the last variable denotes s. -/
def leading := (u-1)^3*(3*u-1)*(4*u-1)*(9*u-1)*apparent

/-- The computational part checks both the residual and the nonzero term
count of the two sides. The count guards against accidentally empty input. -/
def certify (n : Nat) (l r : Poly) : Bool :=
  let a := l.reduce
  let b := r.reduce
  a.terms.length == n && b.terms.length == n && check a b

theorem certify_sound {l r : Poly} {n : Nat} (h : certify n l r = true) :
    l.denote = r.denote := by
  have hc := (Bool.and_eq_true _ _).mp h
  simpa only [denote_reduce] using sound _ _ hc.2

end Cue.Period
