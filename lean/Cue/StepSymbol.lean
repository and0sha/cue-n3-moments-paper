import Cue.StepPoly

/-! Symbolic elimination using the first two nonconstant coefficients
of the main Euler equation. The j-th derivative row is scaled by 2^j
to keep all certificates integral at the pair exponent. -/
namespace Cue.StepSymbol
open Poly Period StepPoly EdgeFactors

structure Trio where
  x : Poly
  y : Poly
  z : Poly

def mul (r : Poly) (t : Trio) : Trio :=
  ⟨(r*t.x).reduce,(r*t.y).reduce,(r*t.z).reduce⟩
def times (t q : Trio) : Trio :=
  ⟨(t.x*q.x).reduce,(t.y*q.x + t.x*q.y).reduce,
    (t.z*q.x + t.y*q.y + t.x*q.z).reduce⟩
def add (t q : Trio) : Trio :=
  ⟨(t.x+q.x).reduce,(t.y+q.y).reduce,(t.z+q.z).reduce⟩

def twice : Face → Poly
  | .triple => 8*k+18
  | .radial => 6*k+10
  | .pair => 4*k+5

def lift (r : Poly) (t : Trio) : Trio :=
  ⟨(r*t.x).reduce,((r+2)*t.y+r*t.x).reduce,((r+4)*t.z+(r+2)*t.y).reduce⟩

def iter (f : Face) : ℕ → Trio
  | 0 => ⟨e₀,e₁,e₂⟩
  | j+1 => lift (twice f-2*cn j) (iter f j)

def atom (b : Bool) (j : ℕ) : Trio := ⟨z b j 0,z b j 1,z b j 2⟩
def partialRow (f : Face) (b : Bool) : ℕ → Trio
  | 0 => ⟨0,0,0⟩
  | j+1 => add (partialRow f b j)
    (mul (2^(7-j)) (times (atom b j) (iter f j)))

def P (f : Face) := partialRow f false 8
def Q (f : Face) := partialRow f true 8

def R : Face → Poly
  | .triple => 9*k^2*(2*k+7)
  | .radial => 12*k^2*(k+3)
  | .pair => 32*k^2*(2*k+3)
def T : Face → Poly
  | .triple => 2*(k+4)*(4*k+7)*(4*k+9)
  | .radial => (2*k+5)*(3*k+4)*(3*k+5)
  | .pair => (k+2)*(4*k+3)*(4*k+5)

def A := 12*(k+2)*(k+3)*(4*k+13)
def B := 6*(k+2)*(4*k+9)*(4*k+13)
def C := 144*(k+1)*(k+2)*(2*k+3)*(4*k+9)*(4*k+11)*(4*k+13)
def H := 1448*k^3+10832*k^2+25224*k+19023

def high (f : Face) := 128*9*scale*T f*e₀

theorem triple : (R .triple * (Q .triple).x).denote = (high .triple).denote :=
  sound _ _ (by native_decide)

theorem radial : (A*(R .radial * (Q .radial).y - high .radial)).denote =
    (R .radial * (P .radial).y).denote :=
  sound _ _ (by native_decide)

theorem pair :
    ((B*C).reduce*(R .pair * (Q .pair).z - high .pair)).denote =
    (R .pair * (C*(P .pair).z-(B*H).reduce*(P .pair).y)).denote :=
  sound _ _ (by native_decide)

end Cue.StepSymbol
