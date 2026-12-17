import Cue.PackedForm

/-!
# A proof-producing interface to the sparse calculator

Each witness carries the original polynomial, a small expression and a
proof that their interpretations agree. Both the support test and the
integer equality in `verify` will be discharged by kernel reduction.
-/
namespace Cue.Packed
open Poly

structure Witness where
  p : Poly
  f : Form
  eq : f.den = p.denote

namespace Witness

def atom (p : Poly) : Witness := ⟨p,.literal p.terms,rfl⟩

def params (l : List Cell) : Witness := ⟨⟨cells l⟩,.params l,rfl⟩

def single (t : Term) : Witness :=
  ⟨⟨[t]⟩,.term t,by rw [Form.den_term]; simp [denote,denL_cons]⟩

def column (a b c d : ℕ) (l : List Cell) : Witness :=
  let t : Term := (⟨a,b,c,d,0,0⟩,1)
  ⟨⟨(cells l).map (times t)⟩,.mul (.oneTerm t) (.params l),(denL_times _ _).symm⟩

def cn (z : ℤ) : Witness := single (Exps.zero,z)
def var (i : Idx) : Witness := single (Exps.unit i,1)

def add (x y : Witness) : Witness :=
  ⟨x.p + y.p,.add x.f y.f,by rw [Form.den,x.eq,y.eq,denote_add]⟩

def neg (x : Witness) : Witness :=
  ⟨-x.p,.neg x.f,by rw [Form.den,x.eq,denote_neg]⟩

def mul (x y : Witness) : Witness :=
  ⟨x.p * y.p,.mul x.f y.f,by rw [Form.den,x.eq,y.eq,denote_mul]⟩

def reduce (x : Witness) : Witness :=
  ⟨x.p.reduce,x.f,by rw [x.eq,denote_reduce]⟩

def diff (i : Idx) (x : Witness) : Witness :=
  ⟨Poly.diff i x.p,.deriv i x.f,by rw [Form.den_deriv,x.eq,denote_diff]⟩

instance (n : ℕ) : OfNat Witness n := ⟨cn n⟩
instance : Inhabited Witness := ⟨0⟩
instance : Add Witness := ⟨add⟩
instance : Neg Witness := ⟨neg⟩
instance : Sub Witness := ⟨fun x y => add x (neg y)⟩
instance : Mul Witness := ⟨mul⟩
def power (x : Witness) : ℕ → Witness
  | 0 => 1
  | n+1 => power x n * x
instance : Pow Witness ℕ := ⟨power⟩

/-- Both sides count in the bound, so the integer comparison certifies
a polynomial identity even for signed coefficients. -/
def verify (r : Radix) (x y : Witness) : Bool :=
  r.valid (x.f.box.plus y.f.box) && (x.f.value r == y.f.value r)

theorem sound (r : Radix) (x y : Witness) (h : verify r x y = true) :
    x.p.denote = y.p.denote := by
  obtain ⟨hb,he⟩ := (Bool.and_eq_true _ _).mp h
  have ev := beq_iff_eq.mp he
  rw [Form.exact_value, Form.exact_value] at ev
  rw [← x.eq,← y.eq]
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply unique (x.f.fits.add y.f.fits.neg) hb
  rw [map_add,map_neg,ev,add_neg_cancel]

theorem certify (r : Radix) (x y : Witness) {a b : Poly}
    (hx : x.p = a) (hy : y.p = b) (h : verify r x y = true) :
    a.denote = b.denote := by
  rw [← hx,← hy]
  exact sound r x y h

end Witness
end Cue.Packed
