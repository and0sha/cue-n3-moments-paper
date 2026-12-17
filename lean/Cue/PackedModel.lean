import Cue.Period

/-!
# Reified identities for Theorem 3.1

The projection of each witness is built with the very same operations
as in `Period`. Matching the original sides of the equations is checked
by definitional equality, separately from the integer comparisons.
-/
namespace Cue.Packed.Model
open Witness
def main := ExactData.main
def down := ExactData.down

def P := ExactData.pu.map params
def Q := ExactData.qs.map params
def dn := ExactData.dn.map params

def e₀ := var 0
def e₁ := var 1
def e₂ := var 2
def e₃ := var 3
def k := var 4
def u := var 5
def A := 3*e₀ - 2*e₁ + e₂
def B := 3*e₃ - 2*u*e₂ + u^2*e₁
def E (p : Witness) := 3*e₀*diff 1 p + 2*e₁*diff 2 p + e₂*diff 3 p
def H (p : Witness) := e₁*diff 1 p + 2*e₂*diff 2 p + 3*e₃*diff 3 p
def F (p : Witness) := -(e₁*diff 0 p) - 2*e₂*diff 1 p - 3*e₃*diff 2 p

def a (v : Fields) := e₃*v.f
def b (v : Fields) := (-a v + A*v.g + e₀*(F A)*v.j).reduce
def c0 (v : Fields) := (A*v.h - H A*v.j).reduce
def c (v : Fields) := e₀*c0 v
def X (v : Fields) (p : Witness) := a v*E p + b v*H p + c v*F p
/-- X(A)/A. Tangency is proved for arbitrary input in Cue.Tangency. -/
def W (v : Fields) := (-2*a v + v.g*H A + e₀*v.h*F A).reduce
def T (v : Fields) := (3*b v + e₂*v.f - e₁*c0 v).reduce
def J (v : Fields) (weight : Witness) := (E (a v) + H (b v) + F (c v) + weight*b v).reduce

def R (v : Fields) := (J v 9 - (k+3)*T v + k*W v).reduce
def lhs (v : Fields) := B*R v + (k-5)*X v B
def d := (u-5)^2*(k+1)*(k+2)*(k-2)*(k-3)*(k-4)

def dm := (k+2)*(2*k-1)*(k-1)*(k-2)*(k-3)
def shiftLHS (v : Fields) (upward : Bool) :=
  let reg := if upward then J v 9 - (k+4)*T v + k*W v
             else J v 9 - (k+3)*T v + (k-1)*W v
  B*reg.reduce + (k-4)*X v B

def degree (p : Witness) :=
  e₀ * diff 0 p + e₁ * diff 1 p + e₂ * diff 2 p + e₃ * diff 3 p

def reverse11 (p : Witness) := atom (Period.reverse11 p.p)

def gaugeCoeff (j : Nat) : Witness :=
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

end Cue.Packed.Model
