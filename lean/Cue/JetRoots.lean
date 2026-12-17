import Cue.JetBase

/-! # Resonance in the normalized recurrence
Only the ordinary roots can meet an indicial root after a positive
integer shift. All the earlier Taylor forcing terms are then zero. -/
noncomputable section
namespace Cue.JetRoots
open JetBase EdgeData EdgeFactors Cone ResidueParameter
variable {k z : ℂ} {m j n : ℕ}

theorem neg_falling (z : ℂ) (j : ℕ) :
    falling z j = (-1:ℂ)^j * rise (-z) j := by
  induction j with
  | zero => simp [falling_zero,rise]
  | succ j ih =>
    rw [falling_succ,ih,pow_succ,rise]
    ring

theorem diagonal (k z : ℂ) :
    ∑ j ∈ Finset.range 7, lead k j * falling z j = ind k (-z) := by
  rw [← indicial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_falling];ring

theorem root_eq (hz : Root k z) : ind k (-z) = 0 := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ind,w₄,w₃,w₂]
  ring_nf
  simp

theorem root_class (hz : Root k z) :
    (∃ r : ℕ, z = r ∧ r < 3) ∨ ∃ f : Face, z = -root f k := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨0,by simp,by decide⟩
  · exact .inl ⟨1,by simp,by decide⟩
  · exact .inl ⟨2,by simp,by decide⟩
  · exact .inr ⟨.triple,rfl⟩
  · exact .inr ⟨.radial,rfl⟩
  · exact .inr ⟨.pair,rfl⟩

theorem no_taylor_of_nonresonant (hk : Cone.Nonresonant k) (f : Face) (j : ℤ) :
    root f k ≠ j := by
  obtain ⟨h₁,h₂,h₃⟩ := avoid_taylor hk j
  cases f
  · exact h₁
  · exact h₂
  · exact h₃

theorem no_taylor (hk : k ∈ domain) (f : Face) (j : ℤ) :
    root f k ≠ j :=
  no_taylor_of_nonresonant hk.2 f j

theorem disjoint_of_nonresonant (hk : Cone.Nonresonant k) (f g : Face) (hn : 0 < n) :
    root f k + n ≠ root g k := by
  have hu := (avoids f hk n).2
  have he : root f k + n ≠ root f k := fun h =>
    (Nat.cast_ne_zero (R := ℂ)).mpr hn.ne' (add_left_cancel (h.trans (add_zero _).symm))
  cases f <;> cases g <;> first | exact hu.1 | exact hu.2 | exact he

theorem disjoint (hk : k ∈ domain) (f g : Face) (hn : 0 < n) :
    root f k + n ≠ root g k :=
  disjoint_of_nonresonant hk.2 f g hn

theorem resonance_of_nonresonant (hk : Cone.Nonresonant k) (hz : Root k z) (hn : 0 < n)
    (hd : ind k (-(z+n)) = 0) :
    ∃ r : ℕ, z = r ∧ r + n < 3 := by
  have hw : Root k (z+n) := by
    rcases ind_zero_of_nonresonant hk hd with h|h|h|h|h|h
    · exact .inl (neg_eq_zero.mp h)
    · exact .inr (.inl (neg_injective h))
    · exact .inr (.inr (.inl (neg_injective h)))
    · exact .inr (.inr (.inr (.inr (.inl (by linear_combination -h)))))
    · exact .inr (.inr (.inr (.inl (by linear_combination -h))))
    · exact .inr (.inr (.inr (.inr (.inr (by linear_combination -h)))))
  rcases root_class hz with ⟨r,rfl,_⟩|⟨f,rfl⟩
  · rcases root_class hw with ⟨l,he,hl⟩|⟨g,he⟩
    · have hr : r+n = l := by exact_mod_cast he
      exact ⟨r,rfl,hr ▸ hl⟩
    · exfalso
      apply no_taylor_of_nonresonant hk g (-(r:ℤ)-n)
      push_cast
      linear_combination he
  · rcases root_class hw with ⟨l,he,_⟩|⟨g,he⟩
    · exfalso
      apply no_taylor_of_nonresonant hk f ((n:ℤ)-l)
      push_cast
      linear_combination -he
    · exfalso
      apply disjoint_of_nonresonant hk g f hn
      linear_combination he

theorem resonance (hk : k ∈ domain) (hz : Root k z) (hn : 0 < n)
    (hd : ind k (-(z+n)) = 0) :
    ∃ r : ℕ, z = r ∧ r + n < 3 :=
  resonance_of_nonresonant hk.2 hz hn hd

theorem forcing_zero_of_nonresonant {A : ℕ → ℕ → ℂ} (ha : ∀ j m, m+j < 3 → A j m = 0)
    (hk : Cone.Nonresonant k) (hz : Root k z) (hn : 0 < n)
    (hd : ind k (-(z+n)) = 0) (hm : m ≤ n) (j : ℕ) :
    A j m * falling (z+↑(n-m)) j = 0 := by
  obtain ⟨r,rfl,hr⟩ := resonance_of_nonresonant hk hz hn hd
  by_cases h : m+j < 3
  · rw [ha j m h,zero_mul]
  apply mul_eq_zero_of_right
  unfold falling
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (show r+(n-m) < j by omega))
    (by simp only [Nat.cast_add,sub_self])

theorem forcing_zero {A : ℕ → ℕ → ℂ} (ha : ∀ j m, m+j < 3 → A j m = 0)
    (hk : k ∈ domain) (hz : Root k z) (hn : 0 < n)
    (hd : ind k (-(z+n)) = 0) (hm : m ≤ n) (j : ℕ) :
    A j m * falling (z+↑(n-m)) j = 0 :=
  forcing_zero_of_nonresonant ha hk.2 hz hn hd hm j

end Cue.JetRoots
