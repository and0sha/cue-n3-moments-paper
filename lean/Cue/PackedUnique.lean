import Cue.PackedBounds
import Mathlib.Tactic.Ring

/-!
# A lossless integer test

The point is deterministic. An equality there implies a polynomial
identity only after checking the support bounds and a strict bound on
the absolute coefficient sum of the difference. The proof removes the
least occupied digit at each step. Its coefficient must be divisible
by the base, so the absolute bound forces it to vanish.
-/
namespace Cue.Packed
open Poly

structure Radix where
  bits : ℕ
  e : ℕ
  k : ℕ
  u : ℕ
  deriving Repr

def Radix.base (r : Radix) : ℤ := (2:ℤ)^r.bits

def Radix.index (r : Radix) (m : Exps) : ℕ :=
  m.k + r.k * (m.u + r.u * (m.b + r.e * (m.c + r.e * m.d)))

def Radix.valid (r : Radix) (b : Box) : Bool :=
  (b.lo == b.hi) && (b.hi < r.e) && (b.k < r.k) && (b.u < r.u) &&
  (b.mass < (1 <<< r.bits))

private theorem digit {a b c d m : ℕ} (ha : a < m) (hc : c < m)
    (h : a + m*b = c + m*d) : a = c ∧ b = d := by
  have he := congrArg (· % m) h
  change (a+m*b)%m = (c+m*d)%m at he
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at he
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

variable {r : Radix} {v : Box} {x y : Exps} {p : Ring6}

theorem Radix.injective (hr : r.valid v = true)
    (hx : v.contains x) (hy : v.contains y) (h : r.index x = r.index y) : x = y := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  simp only [Box.contains,grade] at hx hy
  obtain ⟨hk,h1⟩ := digit (a := x.k) (c := y.k) (m := r.k) (by omega) (by omega) h
  obtain ⟨hu,h2⟩ := digit (a := x.u) (c := y.u) (m := r.u) (by omega) (by omega) h1
  obtain ⟨hb,h3⟩ := digit (a := x.b) (c := y.b) (m := r.e) (by omega) (by omega) h2
  obtain ⟨hc,hd⟩ := digit (a := x.c) (c := y.c) (m := r.e) (by omega) (by omega) h3
  have ha : x.a = y.a := by omega
  cases x
  cases y
  simp_all only

theorem Radix.small (hr : r.valid v = true) : v.mass < r.base.natAbs := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hr
  simpa [Radix.base,Nat.shiftLeft_eq,Int.natAbs_pow] using hr.2

def Radix.point (r : Radix) : Idx → ℤ :=
  ![1, r.base^(r.k*r.u), r.base^(r.k*r.u*r.e), r.base^(r.k*r.u*r.e*r.e),
    r.base, r.base^r.k]

noncomputable def atCode (r : Radix) := MvPolynomial.eval r.point

theorem at_digit (r : Radix) (m : Exps) (c : ℤ) :
    atCode r (MvPolynomial.monomial m.idx c) = c * r.base ^ r.index m := by
  rw [atCode,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (by intro; simp)]
  simp only [Idx,Fin.prod_univ_succ,Exps.idx_apply,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change c * (1 ^ m.a * ((r.base ^ (r.k*r.u)) ^ m.b *
    ((r.base ^ (r.k*r.u*r.e)) ^ m.c * ((r.base ^ (r.k*r.u*r.e*r.e)) ^ m.d *
      (r.base ^ m.k * (r.base ^ r.k) ^ m.u))))) = _
  rw [one_pow,one_mul]
  simp only [← pow_mul,← pow_add]
  congr 2
  unfold Radix.index
  ring

def amount (l : List Term) := (l.map Prod.snd).sum

theorem amount_le (l : List Term) : (amount l).natAbs ≤ total l := by
  induction l with
  | nil => simp [amount,total]
  | cons t l ih =>
    rw [total_cons]
    change (t.2 + amount l).natAbs ≤ _
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem single_digit (l : List Term) (m : Exps) (h : ∀ t ∈ l, t.1 = m) :
    denL l = MvPolynomial.monomial m.idx (amount l) := by
  induction l with
  | nil => simp [amount]
  | cons t l ih =>
    rw [denL_cons,ih (fun a ha => h a (List.mem_cons_of_mem t ha)),denT,h t List.mem_cons_self]
    change _ = MvPolynomial.monomial m.idx (t.2 + amount l)
    rw [map_add]

theorem above (r : Radix) (l : List Term) (n : ℕ) (h : ∀ t ∈ l, n ≤ r.index t.1) :
    r.base ^ n ∣ atCode r (denL l) := by
  induction l with
  | nil => rw [denL_nil,map_zero]; exact dvd_zero _
  | cons t l ih =>
    rw [denL_cons,map_add,denT,at_digit]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ (h t List.mem_cons_self)) _)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem strip (l : List Term) :
    denL (l.filter fun t => decide (t.2 ≠ 0)) = denL l ∧
    total (l.filter fun t => decide (t.2 ≠ 0)) = total l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    simp only [decide_not] at ih
    by_cases h : t.2 = 0
    · simp [h,denL_cons,total_cons,denT,ih]
    · simp [h,denL_cons,total_cons,ih]

private theorem recover (hr : r.valid v = true) (n : ℕ) (l : List Term)
    (hl : l.length ≤ n) (hs : total l ≤ v.mass) (hm : ∀ t ∈ l, v.contains t.1)
    (hz : atCode r (denL l) = 0) : denL l = 0 := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,denL_nil]
  | succ n ih =>
    by_cases he : l = []
    · rw [he,denL_nil]
    have hn : l.toFinset.Nonempty := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l he
      exact ⟨a,List.mem_toFinset.mpr ha⟩
    obtain ⟨m,hm₀,hmin⟩ := Finset.exists_min_image l.toFinset (fun t => r.index t.1) hn
    have hin := List.mem_toFinset.mp hm₀
    let f := fun t : Term => decide (t.1 = m.1)
    let low := l.filter f
    let high := l.filter fun t => !f t
    have hp : (low ++ high).Perm l := List.filter_append_perm f l
    have hd : denL low + denL high = denL l := by
      rw [← denL_append]
      exact (hp.map denT).sum_eq
    have ht : total low + total high = total l := by
      rw [← total_append]
      exact (hp.map _).sum_eq
    have hlow : denL low = MvPolynomial.monomial m.1.idx (amount low) :=
      single_digit _ _ fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2
    have hhigh : r.base ^ (r.index m.1+1) ∣ atCode r (denL high) := by
      apply above
      intro t ht
      have hh := (List.mem_filter.mp ht)
      refine Nat.lt_of_le_of_ne (hmin t (List.mem_toFinset.mpr hh.1)) ?_
      intro h
      have he := r.injective hr (hm m hin) (hm t hh.1) h
      simpa [f,he] using hh.2
    rw [← hd,map_add,hlow,at_digit] at hz
    have hdvd : r.base ∣ amount low := by
      rw [pow_succ,← neg_eq_of_add_eq_zero_right hz,dvd_neg,mul_comm (amount low)] at hhigh
      have hn : r.base ≠ 0 := pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp hhigh
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      (lt_of_le_of_lt ((amount_le low).trans (by omega : total low ≤ v.mass)) (r.small hr))
    rw [← hd,hlow,ha,map_zero,zero_add]
    apply ih
    · have hle : high.length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨m,hin,by simp [f]⟩
      omega
    · omega
    · exact fun _ ht => hm _ (List.mem_filter.mp ht).1
    · simpa [ha] using hz

theorem unique (h : Fits v p) (hr : r.valid v = true)
    (hz : atCode r p = 0) : p = 0 := by
  obtain ⟨l,rfl,hs,hm⟩ := h
  obtain ⟨hd,ht⟩ := strip l
  rw [← hd] at hz ⊢
  apply recover hr _ _ (le_refl _) (ht.trans hs).le _ hz
  intro t ht
  exact hm t (List.mem_filter.mp ht).1 (of_decide_eq_true (List.mem_filter.mp ht).2)

end Cue.Packed
