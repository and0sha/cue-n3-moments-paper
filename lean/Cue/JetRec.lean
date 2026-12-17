import Cue.JetRoots

/-! # Frobenius recurrence for each normalized solution
Use the free data a(0)=1 and take the further resonant coefficients
at ordinary exponents to be zero. The forcing vanishes at those steps. -/
noncomputable section
namespace Cue.JetRec
open JetBase JetRoots EdgeData ResidueParameter

def term (A : ℕ → ℕ → ℂ) (z : ℂ) (a : ℕ → ℂ) (n j m : ℕ) :=
  if m ≤ n then A j m * (falling (z+↑(n-m)) j * a (n-m)) else 0

def lower (M : ℕ) (A : ℕ → ℕ → ℂ) (z : ℂ) (a : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range M, term A z a n j (m+1)

def row (M : ℕ) (A : ℕ → ℕ → ℂ) (k z : ℂ) (n : ℕ) (prev : ∀ i : ℕ, i < n → ℂ) :=
  if n = 0 then (1:ℂ)
  else -lower M A z (fun i => if h : i < n then prev i h else 0) n / ind k (-(z+n))

def seq (M : ℕ) (A : ℕ → ℕ → ℂ) (k z : ℂ) : ℕ → ℂ :=
  Nat.strongRec (motive := fun _ => ℂ) (row M A k z)

variable {k z : ℂ} {M : ℕ} {A : ℕ → ℕ → ℂ} {a : ℕ → ℂ}

theorem zero (M : ℕ) (A : ℕ → ℕ → ℂ) (k z : ℂ) : seq M A k z 0 = 1 := by
  rw [seq,Nat.strongRec_eq,row,if_pos rfl]

theorem step (M : ℕ) (A : ℕ → ℕ → ℂ) (k z : ℂ) {n : ℕ} (hn : 0 < n) :
    seq M A k z n = -lower M A z (seq M A k z) n / ind k (-(z+n)) := by
  rw [seq,Nat.strongRec_eq,row,if_neg hn.ne']
  congr 2
  unfold lower
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  have h : n-(m+1) < n := by omega
  simp only [term,dif_pos h]

theorem lower_zero_of_nonresonant (M : ℕ) (a : ℕ → ℂ) (ha : ∀ j m, m+j < 3 → A j m = 0)
    (hk : Cone.Nonresonant k) (hz : Root k z) {n : ℕ} (hd : ind k (-(z+n)) = 0) :
    lower M A z a n = 0 := by
  unfold lower
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
  rw [term]
  split
  · rename_i hm
    rw [← mul_assoc,forcing_zero_of_nonresonant ha hk hz (by omega) hd hm j,zero_mul]
  · rfl

theorem lower_zero (M : ℕ) (a : ℕ → ℂ) (ha : ∀ j m, m+j < 3 → A j m = 0)
    (hk : k ∈ domain) (hz : Root k z) {n : ℕ} (hd : ind k (-(z+n)) = 0) :
    lower M A z a n = 0 :=
  lower_zero_of_nonresonant M a ha hk.2 hz hd

theorem split_sum (a : ℕ → ℂ) (h₀ : ∀ j ∈ Finset.range 7, A j 0 = lead k j)
    (M n : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range (M+1), term A z a n j m) =
      lower M A z a n + ind k (-(z+n)) * a n := by
  simp_rw [Finset.sum_range_succ' (n := M)]
  rw [Finset.sum_add_distrib,← diagonal, Finset.sum_mul]
  unfold lower
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [term,h₀ j hj,mul_assoc]

theorem recurrence_of_nonresonant (M : ℕ) (hk : Cone.Nonresonant k) (hz : Root k z)
    (h₀ : ∀ j ∈ Finset.range 7, A j 0 = lead k j)
    (ha : ∀ j m, m+j < 3 → A j m = 0) (n : ℕ) :
    (∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range (M+1), term A z (seq M A k z) n j m) = 0 := by
  rw [split_sum _ h₀]
  by_cases hd : ind k (-(z+n)) = 0
  · rw [lower_zero_of_nonresonant M _ ha hk hz hd,hd,zero_mul,add_zero]
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => hd (by simpa [he] using root_eq hz)
  rw [step M A k z hn,mul_div_cancel₀ _ hd,add_neg_cancel]

theorem recurrence (M : ℕ) (hk : k ∈ domain) (hz : Root k z)
    (h₀ : ∀ j ∈ Finset.range 7, A j 0 = lead k j)
    (ha : ∀ j m, m+j < 3 → A j m = 0) (n : ℕ) :
    (∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range (M+1), term A z (seq M A k z) n j m) = 0 :=
  recurrence_of_nonresonant M hk.2 hz h₀ ha n

end Cue.JetRec
