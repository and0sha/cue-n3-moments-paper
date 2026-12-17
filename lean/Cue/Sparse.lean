import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases

/-!
A small reflected polynomial calculator with a proof of soundness in Mathlib.
Indices 0,1,2,3,4,5 stand for e₀,e₁,e₂,e₃,k,u respectively. All powers
and coefficients are unbounded naturals and integers. The sparse
normalizer uses sorting. A separate exact Kronecker substitution with
proved support and size bounds is provided in Cue.PackedUnique.
-/
namespace Cue
open MvPolynomial

abbrev Idx := Fin 6
abbrev Ring6 := MvPolynomial Idx ℤ

structure Exps where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  k : Nat
  u : Nat
  deriving DecidableEq, Ord, Repr, Inhabited

namespace Exps
def get (m : Exps) (i : Idx) : Nat :=
  match i.val with
  | 0 => m.a | 1 => m.b | 2 => m.c | 3 => m.d | 4 => m.k | _ => m.u

def tab (f : Idx → Nat) : Exps := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
def plus (m n : Exps) : Exps :=
  ⟨m.a+n.a, m.b+n.b, m.c+n.c, m.d+n.d, m.k+n.k, m.u+n.u⟩
def unit (i : Idx) := tab (fun j => if i = j then 1 else 0)
def lower (i : Idx) (m : Exps) := tab (fun j => m.get j - if i = j then 1 else 0)
def zero : Exps := ⟨0,0,0,0,0,0⟩

noncomputable def idx (m : Exps) : Idx →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m.get

@[simp] theorem idx_apply (m : Exps) (i : Idx) : m.idx i = m.get i :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem tab_get (f : Idx → Nat) (i : Idx) : (tab f).get i = f i := by
  fin_cases i <;> rfl

@[simp] theorem idx_plus (m n : Exps) : (m.plus n).idx = m.idx + n.idx := by
  ext i
  simp only [idx_apply, Finsupp.add_apply]
  fin_cases i <;> rfl

@[simp] theorem idx_unit (i : Idx) : (unit i).idx = Finsupp.single i 1 := by
  ext j
  simp [unit, tab_get, Finsupp.single_apply]

@[simp] theorem idx_lower (m : Exps) (i : Idx) :
    (m.lower i).idx = m.idx - Finsupp.single i 1 := by
  ext j
  simp [lower, tab_get, Finsupp.single_apply]

@[simp] theorem idx_zero : zero.idx = 0 := by
  ext i
  simp only [idx_apply, Finsupp.zero_apply]
  fin_cases i <;> rfl
end Exps

abbrev Term := Exps × Int
structure Poly where
  terms : List Term
  deriving Inhabited

namespace Poly
def push (a : List Term) (t : Term) : List Term :=
  if t.2 = 0 then a else t :: a

def collect (a : List Term) (t : Term) : List Term :=
  match a with
  | [] => push [] t
  | r :: rest =>
    if t.1 = r.1 then push rest (r.1, r.2 + t.2)
    else push a t

def norm (l : List Term) : List Term :=
  (l.mergeSort (fun s t => (compare s.1 t.1).isLE)).foldl collect []

def times (x y : Term) : Term := (x.1.plus y.1, x.2*y.2)
def negT (x : Term) : Term := (x.1, -x.2)
def diffT (i : Idx) (x : Term) : Term := (x.1.lower i, x.2 * (x.1.get i : Int))
def cn (c : Int) : Poly := ⟨[(Exps.zero,c)]⟩
def var (i : Idx) : Poly := ⟨[(Exps.unit i,1)]⟩
def add (p q : Poly) : Poly := ⟨p.terms ++ q.terms⟩
def neg (p : Poly) : Poly := ⟨p.terms.map negT⟩
def mul (p q : Poly) : Poly :=
  ⟨norm (p.terms.flatMap (fun x => q.terms.map (times x)))⟩
def diff (i : Idx) (p : Poly) : Poly := ⟨p.terms.map (diffT i)⟩
def reduce (p : Poly) : Poly := ⟨norm p.terms⟩
instance (n : Nat) : OfNat Poly n := ⟨cn n⟩
instance : Add Poly := ⟨add⟩
instance : Neg Poly := ⟨neg⟩
instance : Sub Poly := ⟨fun a b => add a (neg b)⟩
instance : Mul Poly := ⟨mul⟩
def power (p : Poly) : Nat → Poly
  | 0 => 1
  | n+1 => power p n * p
instance : Pow Poly Nat := ⟨power⟩

/-- A zero test returning true certifies equality in the polynomial ring. -/
def check (p q : Poly) : Bool := (norm (p-q).terms).isEmpty

noncomputable section
def denT (t : Term) : Ring6 := monomial t.1.idx t.2
def denL (l : List Term) : Ring6 := (l.map denT).sum
def denote (p : Poly) : Ring6 := denL p.terms

@[simp] theorem denL_nil : denL [] = 0 := by simp [denL]
@[simp] theorem denL_cons (r : Term) (rs : List Term) :
    denL (r :: rs) = denT r + denL rs := by simp [denL]
@[simp] theorem denL_append (a b : List Term) : denL (a ++ b) = denL a + denL b := by
  simp [denL]

theorem denL_push (l : List Term) (t : Term) : denL (push l t) = denT t + denL l := by
  unfold push
  split
  · rename_i h
    simp [denT, h]
  · exact denL_cons _ _

theorem denL_collect (l : List Term) (t : Term) :
    denL (collect l t) = denL l + denT t := by
  cases l with
  | nil => simp [collect, denL_push]
  | cons r rs =>
    simp only [collect]
    split
    · rename_i h
      simp only [denL_push, denL_cons, denT, h, map_add]
      ac_rfl
    · rw [denL_push, add_comm]

theorem denL_fold (l acc : List Term) :
    denL (l.foldl collect acc) = denL acc + denL l := by
  induction l generalizing acc with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih, denL_collect, denL_cons, add_assoc]

@[simp] theorem denL_norm (l : List Term) : denL (norm l) = denL l := by
  unfold norm
  rw [denL_fold, denL_nil, zero_add]
  exact ((List.mergeSort_perm l _).map denT).sum_eq

theorem denL_times (x : Term) (l : List Term) :
    denL (l.map (times x)) = denT x * denL l := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, denL_cons, ih, denL_cons, mul_add]
    simp only [denT, times, Exps.idx_plus, monomial_mul]

theorem denL_prod (l r : List Term) :
    denL (l.flatMap fun x => r.map (times x)) = denL l * denL r := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, denL_append, denL_times, ih, denL_cons, add_mul]

theorem denL_neg (l : List Term) : denL (l.map negT) = -denL l := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, denL_cons, ih, denL_cons]
    simp [denT, negT, add_comm]

theorem denL_diff (i : Idx) (l : List Term) :
    denL (l.map (diffT i)) = pderiv i (denL l) := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, denL_cons, ih, denL_cons, map_add]
    simp only [denT, diffT, Exps.idx_lower, pderiv_monomial, Exps.idx_apply]

@[simp] theorem denote_cn (n : Int) : denote (cn n) = C n := by
  simp [denote, cn, denT]
@[simp] theorem denote_var (i : Idx) : denote (var i) = X i := by
  simp [denote, var, denT, X]
@[simp] theorem denote_add (p q : Poly) : denote (p + q) = denote p + denote q :=
  denL_append _ _
@[simp] theorem denote_neg (p : Poly) : denote (-p) = -denote p := denL_neg _
@[simp] theorem denote_sub (p q : Poly) : denote (p-q) = denote p - denote q := by
  change denote (p + -q) = _
  rw [denote_add, denote_neg, sub_eq_add_neg]
@[simp] theorem denote_mul (p q : Poly) : denote (p*q) = denote p * denote q := by
  change denL (norm _) = _
  rw [denL_norm, denL_prod]
  rfl
@[simp] theorem denote_diff (i : Idx) (p : Poly) :
    denote (diff i p) = pderiv i (denote p) := denL_diff _ _
@[simp] theorem denote_reduce (p : Poly) : denote (reduce p) = denote p := denL_norm _
@[simp] theorem denote_ofNat (n : Nat) : denote (OfNat.ofNat n) = (n : Ring6) := by
  change denote (cn ↑n) = _
  rw [denote_cn, C_eq_coe_nat]
@[simp] theorem denote_pow (p : Poly) (n : Nat) : denote (p^n) = denote p ^ n := by
  induction n with
  | zero => change denote (cn 1) = _; rw [denote_cn, map_one, pow_zero]
  | succ n ih =>
    change denote (p^n * p) = _
    rw [denote_mul, ih, pow_succ]

theorem sound (p q : Poly) (h : check p q = true) : denote p = denote q := by
  have hz : norm (p-q).terms = [] := List.isEmpty_iff.mp h
  apply sub_eq_zero.mp
  rw [← denote_sub, denote, ← denL_norm, hz, denL_nil]
end
end Poly
end Cue
