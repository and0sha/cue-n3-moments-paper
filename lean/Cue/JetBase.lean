import Cue.EdgeFactors

/-! # The six exponents at the regular singular point s = 1 -/
noncomputable section
namespace Cue.JetBase

def falling (z : ℂ) (j : ℕ) := ∏ i ∈ Finset.range j, (z - (i:ℂ))

def Root (k z : ℂ) :=
  z = 0 ∨ z = 1 ∨ z = 2 ∨ z = -Cone.w₄ k ∨ z = -Cone.w₃ k ∨ z = -Cone.w₂ k

theorem falling_zero (z : ℂ) : falling z 0 = 1 := by simp [falling]

theorem falling_succ (z : ℂ) (j : ℕ) :
    falling z (j+1) = falling z j * (z-j) := by rw [falling, Finset.prod_range_succ, falling]

end Cue.JetBase
