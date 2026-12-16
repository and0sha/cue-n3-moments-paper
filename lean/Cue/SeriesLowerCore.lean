import Cue.FirstCenter

/-! # Quantitative estimates for small real angular sectors -/
noncomputable section
namespace Cue.SeriesLowerCore
open FirstCenter FirstBound Complex
open scoped Real

variable {t h x y : ℝ}

/-- The quadratic error in replacing a shifted root by its angular tangent. -/
theorem shift_bound (ht : 0 < t) (hh : 0 < h) (hht : h ≤ t)
    (hx : |x| ≤ 5 * Real.sqrt t) (hs : 5 * Real.sqrt t ≤ 1) :
    ‖shifted h x + I * x‖ ≤ 26 * t := by
  have hn : ‖I * (x:ℂ)‖ = |x| := by simp
  have he := norm_exp_sub_one_sub_id_le (x := I * x) (by rw [hn]; exact hx.trans hs)
  rw [hn] at he
  rw [show shifted h x + I * x = (h:ℂ) - (unit x - 1 - I * x) by unfold shifted;ring]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_of_nonneg hh.le]
  apply (add_le_add hht he).trans
  nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2, Real.sq_sqrt ht.le]

theorem chord (hxy : |x-y| ≤ Real.pi) :
    |x-y|/2 ≤ ‖shifted h x - shifted h y‖ := by
  have hi := Real.mul_abs_le_abs_sin (x := (x-y)/2) (by
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; linarith)
  have hu : unit (x-y) * unit y = unit x := by
    unfold unit
    rw [← Complex.exp_add,ofReal_sub,show I * ((x:ℂ)-y) + I*y = I*x by ring]
  rw [show shifted h x - shifted h y = -((unit (x-y)-1) * unit y) by
      rw [sub_mul,hu]; unfold shifted; ring,
    norm_neg,norm_mul,unit,unit,norm_exp_I_mul_ofReal,mul_one,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  have hh : (1:ℝ)/2 ≤ 2/π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ |x-y|/2 by positivity)]

theorem radius (ht : 0 < t) : ∃ h : ℝ, 0 < h ∧ h ≤ t ∧ (1+h)^2 = 1+t := by
  have he := Real.sq_sqrt (show 0 ≤ 1+t by linarith)
  have hp := Real.sqrt_nonneg (1+t)
  have hl : 1 < Real.sqrt (1+t) := by nlinarith
  refine ⟨Real.sqrt (1+t)-1,by linarith,by nlinarith,?_⟩
  rw [add_sub_cancel,he]

end Cue.SeriesLowerCore
