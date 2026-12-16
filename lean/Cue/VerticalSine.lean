import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Cue.VerticalLiouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Sine division for periodic entire functions
The points on the integer lattice are filled by the quotient of
derivatives. One unit of translation changes the sign of the result. -/
noncomputable section
namespace Cue.VerticalSine
open Filter Set Function Complex
open scoped Topology Real

def S (z : ℂ) := sin (z*π)

def D (z : ℂ) := cos (z*π)*π

def quotient (F : ℂ → ℂ) (z : ℂ) :=
  if S z = 0 then deriv F z / D z else (F z - F 0)/S z

variable {F : ℂ → ℂ} {z : ℂ}

theorem derivative (z : ℂ) : HasDerivAt S (D z) z := by
  simpa [S,D] using (hasDerivAt_sin (z*π)).comp z ((hasDerivAt_id' z).mul_const (π:ℂ))

theorem differentiable : Differentiable ℂ S := fun z => (derivative z).differentiableAt

theorem simple (hz : S z = 0) : D z ≠ 0 := by
  have h := cos_sq_add_sin_sq (z*π)
  change cos (z*π)^2 + S z ^2 = 1 at h
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  apply mul_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro e
  simp [e] at h

theorem value (hp : Periodic F 1) (hz : S z = 0) : F z = F 0 := by
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp hz
  have h := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
  rw [h]
  simpa using hp.int_mul_eq n

theorem identity (hp : Periodic F 1) (z : ℂ) :
    quotient F z * S z = F z - F 0 := by
  rw [quotient]
  split
  · rename_i h
    rw [h,mul_zero,value hp h,sub_self]
  · exact div_mul_cancel₀ _ (by assumption)

theorem negative (hp : Periodic F 1) (z : ℂ) : quotient F (z+1) = -quotient F z := by
  have hs : S (z+1) = -S z := by simp [S,add_mul,sin_add_pi]
  have hd : D (z+1) = -D z := by simp [D,add_mul,cos_add_pi]
  have he : deriv F (z+1) = deriv F z := by
    rw [← deriv_comp_add_const F 1 z,show (fun x => F (x+1)) = F from funext hp]
  simp only [quotient,hs,neg_eq_zero,hd,he,hp z,div_neg_eq_neg_div]
  split <;> rfl

theorem analytic (hf : Differentiable ℂ F) (hp : Periodic F 1) (z : ℂ) :
    AnalyticAt ℂ (quotient F) z := by
  by_cases hz : S z = 0
  · obtain ⟨_,hf'⟩ := hf.analyticAt z
    obtain ⟨_,hs'⟩ := differentiable.analyticAt z
    have h₁ := hf'.has_fpower_series_dslope_fslope.analyticAt
    have h₂ := hs'.has_fpower_series_dslope_fslope.analyticAt
    have hd : dslope S z z ≠ 0 := by rw [dslope_same,(derivative z).deriv]; exact simple hz
    apply (h₁.div h₂ hd).congr
    filter_upwards [h₂.continuousAt.eventually_ne hd] with w hw
    by_cases h : w = z
    · subst w
      simp only [Pi.div_apply,dslope_same,(derivative z).deriv,quotient,if_pos hz]
    apply (div_eq_iff hw).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    have hs := sub_smul_dslope S z w
    have hu := sub_smul_dslope F z w
    rw [smul_eq_mul,hz,sub_zero] at hs
    rw [smul_eq_mul,value hp hz] at hu
    rw [mul_left_comm,hs,identity hp,hu]
  · apply (((hf.analyticAt z).sub (analyticAt_const (v := F 0))).div
      (differentiable.analyticAt z) hz).congr
    filter_upwards [differentiable.continuous.continuousAt.eventually_ne hz] with w hw
    exact (if_neg hw).symm

end Cue.VerticalSine
