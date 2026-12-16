import Cue.NoZeroTrig

/-! # Growth bounds for the three trigonometric multipliers -/
noncomputable section
namespace Cue.NoZeroTrig
open Complex EdgeFactors
open scoped Real

theorem sine {z : ℂ} (hz : 1 ≤ |z.im|) : 1 ≤ ‖sin (π*z)‖ := by
  rw [mul_comm]
  exact (VerticalExp.lower hz).1

theorem radial_bound {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖T .radial z‖ ≤ (‖(3:ℂ)‖+‖(4:ℂ)‖) * Real.exp (π * |z.im|) := by
  have hs := sine hz
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hs)
  have ht : ‖(3:ℂ) / sin (π*z)^2 - 4‖ ≤ ‖(3:ℂ)‖+‖(4:ℂ)‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_pow]
    exact add_le_add (div_le_self (norm_nonneg _) (one_le_pow₀ hs)) le_rfl
  have he : T .radial z = (3 / sin (π*z)^2 - 4)*cos (π*z) := by
    simp only [T,sin_three_mul]
    field_simp
  rw [he,norm_mul]
  exact mul_le_mul ht (LimitOther.cosine _) (norm_nonneg _) (by positivity)

theorem pair_bound {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖T .pair z‖ ≤ 3 := by
  have hs := sine hz
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hs)
  have he : T .pair z = 1 / sin (π*z)^2 - 2 := by
    simp only [T,cos_two_mul]
    field_simp
    linear_combination 2 * sin_sq_add_cos_sq (π*z)
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_pow,norm_one,Complex.norm_two]
  linarith [div_le_self (show (0:ℝ) ≤ 1 by norm_num) (one_le_pow₀ hs (n := 2))]

theorem bound (f : Face) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ |z.im| →
      ‖T f z‖ ≤ C * Real.exp (π*|z.im|) := by
  cases f
  · refine ⟨2,by norm_num,fun z hz => ?_⟩
    have ht := LimitGrowth.cot_bound (z := 2*z) (by norm_num;linarith)
    rw [cot_eq_cos_div_sin,show (π:ℂ)*(2*z) = 2*(π*z) by ring] at ht
    exact ht.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))
  · exact ⟨‖(3:ℂ)‖+‖(4:ℂ)‖,by positivity,fun _ hz => radial_bound hz⟩
  · exact ⟨3,by norm_num,fun z hz => (pair_bound hz).trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))⟩

end Cue.NoZeroTrig
