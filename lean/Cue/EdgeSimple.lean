import Cue.EdgeOrder

/-! # All nonintegral poles are at most simple off resonance -/
noncomputable section
namespace Cue.EdgeSimple
open Cone EdgeOrder EdgeMellin ResidueParameter Endpoint Filter
open scoped Topology

variable {p k : ℂ}

theorem simple (i : Bool) (hk : k ∈ domain) (hp : ∀ j : ℕ, p+j ≠ 0) :
    OrderLE (transform i k) p 1 := by
  have h₀ (j : ℕ) (h : p+j = 0) : 0 < (0:ℕ) := (hp j h).elim
  have h₁ (j : ℕ) (h : p+j = -1) : 0 < (0:ℕ) := by
    apply (hp (j+1) _).elim
    push_cast
    linear_combination h
  have h₂ (j : ℕ) (h : p+j = -2) : 0 < (0:ℕ) := by
    apply (hp (j+2) _).elim
    push_cast
    linear_combination h
  by_cases h₄ : ∃ l : ℕ, p+l = w₄ k
  · obtain ⟨l,hl⟩ := h₄
    refine order i hk.1 (combine hk.1 h₀ h₁ h₂ (m₄ := 1) (m₃ := 0) (mₚ := 0)
      (fun _ _ => by decide) ?_ ?_)
    · intro j hj
      apply ((avoid_translates hk.2 (2*((l:ℤ)-j))).1 _).elim
      push_cast
      linear_combination hj - hl
    · intro j hj
      apply ((avoid_translates hk.2 ((l:ℤ)-j)).2.2 _).elim
      push_cast
      linear_combination hj - hl
  have h₄' (j : ℕ) (hj : p+j = w₄ k) : 0 < (0:ℕ) := (h₄ ⟨j,hj⟩).elim
  by_cases h₃ : ∃ l : ℕ, p+l = w₃ k
  · obtain ⟨l,hl⟩ := h₃
    refine order i hk.1 (combine hk.1 h₀ h₁ h₂ h₄' (m₃ := 1) (mₚ := 0)
      (fun _ _ => by decide) ?_)
    intro j hj
    apply ((avoid_translates hk.2 (2*((j:ℤ)-l))).2.1 _).elim
    push_cast
    linear_combination hl - hj
  exact order i hk.1 (combine hk.1 h₀ h₁ h₂ h₄' (m₃ := 0) (mₚ := 1)
    (fun j hj => (h₃ ⟨j,hj⟩).elim) (fun _ _ => by decide))

theorem ordinary (i : Bool) (hk : k ∈ domain) (l : ℕ) :
    OrderLE (transform i k) (-l) 3 := by
  refine order i hk.1 (combine hk.1 (m₀ := 1) (m₁ := 1) (m₂ := 1) (m₄ := 0)
    (m₃ := 0) (mₚ := 0) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) ?_ ?_ ?_)
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).1 _).elim
    push_cast
    linear_combination -hj
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).2.1 _).elim
    push_cast
    linear_combination -hj
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).2.2 _).elim
    push_cast
    linear_combination -hj

theorem all_shifts (i : Bool) (hk : k ∈ domain) (f : EdgeFactors.Face) (n : ℕ) :
    ∃ c : ℂ, HasResidue (transform i k) (EdgeFactors.root f k - n) c := by
  have hn (j : ℕ) : EdgeFactors.root f k - n + j ≠ 0 := by
    have ht : EdgeFactors.root f k ≠ ((n:ℤ)-j:ℤ) := by
      obtain ⟨a,b,c⟩ := avoid_taylor hk.2 ((n:ℤ)-j)
      cases f
      · exact a
      · exact b
      · exact c
    intro h
    apply ht
    push_cast
    linear_combination h
  obtain ⟨g,hg,he⟩ := simple i hk hn
  exact ⟨_,g,hg,rfl,by simpa using he⟩

end Cue.EdgeSimple
