import Cue.Sparse

/-!
# Bounds for exact integer evaluation of homogeneous polynomials

An unreduced expansion witnesses the bounds. It is never materialized by
the checker. The first four indeterminates are homogeneous in the final
identities. Track their total degree in an interval and the last two
degrees separately. The sum of absolute values bounds every coefficient,
including after collecting terms with equal exponents.
-/
namespace Cue.Packed
open Poly

def grade (m : Exps) : ℕ := m.a + m.b + m.c + m.d

structure Box where
  lo : ℕ
  hi : ℕ
  k : ℕ
  u : ℕ
  mass : ℕ
  deriving Repr

def Box.contains (b : Box) (m : Exps) : Prop :=
  b.lo ≤ grade m ∧ grade m ≤ b.hi ∧ m.k ≤ b.k ∧ m.u ≤ b.u

def Box.single (t : Term) : Box :=
  ⟨grade t.1, grade t.1, t.1.k, t.1.u, t.2.natAbs⟩

def Box.plus (a b : Box) : Box :=
  if a.mass = 0 then b else if b.mass = 0 then a else
  ⟨min a.lo b.lo, max a.hi b.hi, max a.k b.k, max a.u b.u, a.mass + b.mass⟩

def Box.times (a b : Box) : Box :=
  ⟨a.lo + b.lo, a.hi + b.hi, a.k + b.k, a.u + b.u, a.mass * b.mass⟩

def total (l : List Term) : ℕ := (l.map (fun t => t.2.natAbs)).sum

theorem total_cons (t : Term) (l : List Term) :
    total (t::l) = t.2.natAbs + total l := by simp [total]

theorem total_append (l r : List Term) :
    total (l ++ r) = total l + total r := by simp [total]

theorem total_pos {t : Term} {l : List Term} (ht : t ∈ l) (hne : t.2 ≠ 0) :
    0 < total l := by
  induction l with
  | nil => simp at ht
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.add_pos_left (Int.natAbs_pos.mpr hne) _
    · exact Nat.add_pos_right _ (ih ht)

theorem total_neg (l : List Term) : total (l.map negT) = total l := by
  simp [total, List.map_map, Function.comp_def, negT]

theorem total_row (x : Term) (l : List Term) :
    total (l.map (times x)) = x.2.natAbs * total l := by
  induction l with
  | nil => simp [total]
  | cons y ys ih =>
    rw [List.map_cons, total_cons, ih, total_cons, Nat.mul_add]
    simp only [times, Int.natAbs_mul]

theorem total_mul (l r : List Term) :
    total (l.flatMap fun x => r.map (times x)) = total l * total r := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, total_row, ih, total_cons, Nat.add_mul]

def Fits (b : Box) (p : Ring6) : Prop :=
  ∃ l, denL l = p ∧ total l = b.mass ∧ ∀ t ∈ l, t.2 ≠ 0 → b.contains t.1

variable {a b : Box} {p q : Ring6}

theorem Fits.zero : Fits ⟨0,0,0,0,0⟩ 0 :=
  ⟨[],denL_nil,rfl,by simp⟩

theorem Fits.single (t : Term) : Fits (.single t) (denT t) :=
  ⟨[t],by simp [denL_cons],by simp [total,Box.single],by simp [Box.single,Box.contains]⟩

theorem Fits.neg (h : Fits a p) : Fits a (-p) := by
  obtain ⟨l,rfl,hv,hw⟩ := h
  refine ⟨l.map negT,denL_neg _,(total_neg _).trans hv,?_⟩
  intro t ht hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact hw x hx (by simpa [negT] using hn)

theorem Box.left {m : Exps} (h : a.contains m) (hp : 0 < a.mass) :
    (a.plus b).contains m := by
  unfold plus
  rw [if_neg hp.ne']
  split
  · exact h
  · exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2.1 (le_max_left _ _),
      le_trans h.2.2.1 (le_max_left _ _), le_trans h.2.2.2 (le_max_left _ _)⟩

theorem Box.right {m : Exps} (h : b.contains m) (hp : 0 < b.mass) :
    (a.plus b).contains m := by
  unfold plus
  split
  · exact h
  · rw [if_neg hp.ne']
    exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2.1 (le_max_right _ _),
      le_trans h.2.2.1 (le_max_right _ _), le_trans h.2.2.2 (le_max_right _ _)⟩

theorem Fits.add (h : Fits a p) (g : Fits b q) : Fits (a.plus b) (p+q) := by
  obtain ⟨l,rfl,hl,tl⟩ := h
  obtain ⟨r,rfl,hr,tr⟩ := g
  refine ⟨l++r,denL_append _ _,?_,?_⟩
  · rw [total_append,hl,hr]
    unfold Box.plus
    split_ifs with h1 h2 <;> simp_all only [zero_add,add_zero]
  · intro t ht hn
    rcases List.mem_append.mp ht with he | he
    · exact Box.left (tl t he hn) (hl ▸ total_pos he hn)
    · exact Box.right (tr t he hn) (hr ▸ total_pos he hn)

theorem Box.mul_mem {x y : Exps} (hx : a.contains x) (hy : b.contains y) :
    (a.times b).contains (x.plus y) := by
  have eq : grade (x.plus y) = grade x + grade y := by
    simp only [grade,Exps.plus]
    omega
  unfold contains
  rw [eq]
  exact ⟨Nat.add_le_add hx.1 hy.1,Nat.add_le_add hx.2.1 hy.2.1,
    Nat.add_le_add hx.2.2.1 hy.2.2.1,Nat.add_le_add hx.2.2.2 hy.2.2.2⟩

theorem Fits.mul (h : Fits a p) (g : Fits b q) : Fits (a.times b) (p*q) := by
  obtain ⟨l,rfl,hl,tl⟩ := h
  obtain ⟨r,rfl,hr,tr⟩ := g
  refine ⟨_,denL_prod l r,by rw [total_mul,hl,hr]; rfl,?_⟩
  intro t ht hn
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,hxy⟩ := List.mem_map.mp he
  subst t
  exact Box.mul_mem (tl x hx (left_ne_zero_of_mul hn)) (tr y hy (right_ne_zero_of_mul hn))

def bounds : List Term → Box
  | [] => ⟨0,0,0,0,0⟩
  | t::l => (Box.single t).plus (bounds l)

theorem fits_bounds (l : List Term) : Fits (bounds l) (denL l) := by
  induction l with
  | nil => rw [denL_nil]; exact Fits.zero
  | cons t l ih => rw [denL_cons]; exact (Fits.single t).add ih

end Cue.Packed
