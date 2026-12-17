import Cue.PackedUnique

/-!
# A small expression language for the integer checker

The mass and degree calculation and the integer evaluation are separate.
Differentiation of an expression uses the product rule. The sparse input
blocks depend on k and u alone, a fact used when differentiating the
large homogeneous fields in their first four coordinates.
-/
namespace Cue.Packed
open Poly

abbrev Cell := ℕ × ℕ × ℤ

def entry (v : Cell) : Term := (⟨0,0,0,0,v.1,v.2.1⟩,v.2.2)
def cells (vs : List Cell) : List Term := vs.map entry

def encode (r : Radix) (t : Term) : ℤ :=
  t.2 * ((1 <<< (r.bits * r.index t.1) : ℕ) : ℤ)

theorem encode_eq (r : Radix) (t : Term) :
    encode r t = atCode r (denT t) := by
  rw [denT,at_digit,encode,Nat.shiftLeft_eq,one_mul,Radix.base,← pow_mul]
  simp

def encodeAll (r : Radix) : List Term → ℤ
  | [] => 0
  | t :: ts => encode r t + encodeAll r ts

theorem encodeAll_eq (r : Radix) (ts : List Term) :
    encodeAll r ts = atCode r (denL ts) := by
  induction ts with
  | nil => rw [denL_nil,map_zero]; rfl
  | cons t ts ih => rw [denL_cons,map_add,encodeAll,encode_eq,ih]

inductive Form
  | zero
  | oneTerm (t : Term)
  | params (vs : List Cell)
  | literal (l : List Term)
  | add (a b : Form)
  | mul (a b : Form)
  | neg (a : Form)

namespace Form
noncomputable def den : Form → Ring6
  | zero => 0
  | oneTerm t => denT t
  | params vs => denL (cells vs)
  | literal l => denL l
  | add a b => den a + den b
  | mul a b => den a * den b
  | neg a => -den a

def box : Form → Box
  | zero => ⟨0,0,0,0,0⟩
  | oneTerm t => Box.single t
  | params vs => bounds (cells vs)
  | literal l => bounds l
  | add a b => a.box.plus b.box
  | mul a b => a.box.times b.box
  | neg a => a.box

def value (r : Radix) : Form → ℤ
  | zero => 0
  | oneTerm t => encode r t
  | params vs => encodeAll r (cells vs)
  | literal l => encodeAll r l
  | add a b => value r a + value r b
  | mul a b => value r a * value r b
  | neg a => -value r a

theorem fits (f : Form) : Fits f.box f.den := by
  induction f with
  | zero => exact Fits.zero
  | oneTerm t => exact Fits.single t
  | params vs => exact fits_bounds (cells vs)
  | literal l => exact fits_bounds l
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | neg _ ha => exact ha.neg

theorem exact_value (r : Radix) (f : Form) : value r f = atCode r f.den := by
  induction f with
  | zero => rw [value,den,map_zero]
  | oneTerm t => exact encode_eq r t
  | params vs => exact encodeAll_eq r (cells vs)
  | literal l => exact encodeAll_eq r l
  | add a b ha hb => rw [den,value,map_add,ha,hb]
  | mul a b ha hb => rw [den,value,map_mul,ha,hb]
  | neg a ha => rw [den,value,map_neg,ha]

def sum : Form → Form → Form
  | zero, b => b
  | a, zero => a
  | a,b => add a b

def prod : Form → Form → Form
  | zero, _ => zero
  | _, zero => zero
  | a,b => mul a b

def minus : Form → Form
  | zero => zero
  | a => neg a

theorem den_sum (a b : Form) : (sum a b).den = a.den + b.den := by
  unfold sum
  split <;> simp [den]

theorem den_prod (a b : Form) : (prod a b).den = a.den * b.den := by
  unfold prod
  split <;> simp [den]

theorem den_minus (a : Form) : (minus a).den = -a.den := by
  unfold minus
  split <;> simp [den]

def term (t : Term) := if t.2 = 0 then zero else oneTerm t

theorem den_term (t : Term) : (term t).den = denT t := by
  unfold term
  split
  · rename_i h; simp [den,denT,h]
  · rfl

theorem den_diffT (i : Idx) (x : Term) :
    denT (diffT i x) = MvPolynomial.pderiv i (denT x) := by
  simp only [denT,diffT,Exps.idx_lower,MvPolynomial.pderiv_monomial,Exps.idx_apply]

theorem cells_free (i : Idx) (hi : i.val < 4) (vs : List Cell) :
    MvPolynomial.pderiv i (denL (cells vs)) = 0 := by
  induction vs with
  | nil => rw [show cells [] = [] from rfl,denL_nil,map_zero]
  | cons t vs ih =>
    change MvPolynomial.pderiv i (denL (entry t :: cells vs)) = _
    rw [denL_cons,map_add,ih,add_zero,← den_diffT]
    have he : (entry t).1.get i = 0 := by fin_cases i <;> first | rfl | simp at hi
    simp [denT,diffT,he]

def deriv (i : Idx) : Form → Form
  | zero => zero
  | oneTerm x => term (diffT i x)
  | params vs => if i.val < 4 then zero else literal ((cells vs).map (diffT i))
  | literal l => literal (l.map (diffT i))
  | add a b => sum (deriv i a) (deriv i b)
  | mul a b => sum (prod (deriv i a) b) (prod a (deriv i b))
  | neg a => minus (deriv i a)

theorem den_deriv (i : Idx) (f : Form) :
    (deriv i f).den = MvPolynomial.pderiv i f.den := by
  induction f with
  | zero => rw [deriv,den,map_zero]
  | oneTerm x => rw [deriv,den,den_term,den_diffT]
  | params vs =>
    rw [deriv,den]
    split
    · rename_i h; exact (cells_free i h vs).symm
    · exact denL_diff _ _
  | literal l => exact denL_diff _ _
  | add a b ha hb => rw [deriv,den,den_sum,ha,hb,map_add]
  | mul a b ha hb =>
    rw [deriv,den,den_sum,den_prod,den_prod,ha,hb,Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | neg a ha => rw [deriv,den,den_minus,ha,map_neg]

end Form
end Cue.Packed
