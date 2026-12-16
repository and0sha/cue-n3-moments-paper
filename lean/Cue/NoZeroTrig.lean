import Cue.LimitOther

/-! # Scalar trigonometric multipliers for exterior amplitudes -/
noncomputable section
namespace Cue.NoZeroTrig
open Complex EdgeFactors ResidueParameter StepRate
open scoped Real

def T : Face → ℂ → ℂ
  | .pair => fun z => cos (2*(π*z)) / sin (π*z)^2
  | .radial => fun z => cos (π*z)*sin (3*(π*z)) / sin (π*z)^3
  | .triple => fun z => cos (2*(π*z)) / sin (2*(π*z))

theorem sign (f : Face) (z : ℂ) :
    T f (z-1) * num false f z = num true f z * T f z := by
  have h₂ : 2*((π:ℂ)*(z-1)) = 2*(π*z)-π-π := by ring
  have h₃ : 3*((π:ℂ)*(z-1)) = 3*(π*z)-π-π-π := by ring
  cases f
  · simp only [T,num,h₂,cos_sub_pi,sin_sub_pi,neg_neg,mul_comm]
  · simp only [T,h₃]
    simp only [num,ResiduePhysical.sign,if_true,if_false,Bool.false_eq_true,
      sin_sub_pi,mul_sub,mul_one,cos_sub_pi,ofReal_one,ofReal_neg]
    ring
  · simp only [T,h₂]
    simp only [num,cos_sub_pi,mul_sub,mul_one,sin_sub_pi,neg_neg,neg_sq,mul_comm]

theorem analytic (f : Face) {k : ℂ} (hk : k ∈ domain) :
    AnalyticAt ℂ (T f) k ∧ T f k ≠ 0 := by
  have hs (a : ℂ) (ha : ∀ n : ℤ, a*k ≠ n) : sin (a*(π*k)) ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
    rw [show a*((π:ℂ)*k) = a*k*π by ring] at hn
    exact ha n (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn)
  have h₄ := hs 4 hk.2.1
  have h₃ := hs 3 hk.2.2
  rw [show 4*((π:ℂ)*k) = 2*(2*(π*k)) by ring,sin_two_mul] at h₄
  obtain ⟨hs₂,hc₂⟩ := mul_ne_zero_iff.mp h₄
  have h₂ := (mul_ne_zero_iff.mp hs₂).2
  have h₂' := h₂
  rw [sin_two_mul] at h₂'
  obtain ⟨hs₁,hc₁⟩ := mul_ne_zero_iff.mp h₂'
  have h₁ := (mul_ne_zero_iff.mp hs₁).2
  have sa (a : ℂ) : AnalyticAt ℂ (fun z => sin (a*(π*z))) k :=
    (show Differentiable ℂ (fun z : ℂ => sin (a*(π*z))) by fun_prop).analyticAt _
  have ca : AnalyticAt ℂ (fun z => cos (2*(π*z))) k :=
    (show Differentiable ℂ (fun z : ℂ => cos (2*(π*z))) by fun_prop).analyticAt _
  cases f
  · exact ⟨ca.div (sa 2) h₂,div_ne_zero hc₂ h₂⟩
  · exact ⟨((CrossPair.analytic_T k).mul (sa 3)).div
      ((CrossPair.analytic_S k).pow 3) (pow_ne_zero _ h₁),div_ne_zero
      (mul_ne_zero hc₁ h₃) (pow_ne_zero _ h₁)⟩
  · exact ⟨ca.div ((CrossPair.analytic_S k).pow 2) (pow_ne_zero _ h₁),
      div_ne_zero hc₂ (pow_ne_zero _ h₁)⟩

end Cue.NoZeroTrig
