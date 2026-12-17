import Cue.AbsoluteFix

/-! # Duplication of the transverse factor and the powers in both beta models -/
noncomputable section
namespace Cue.AbsoluteBeta
open Complex Cone Mellin AbsoluteGamma
open scoped Real
variable {k : ℂ}

theorem common (hk : Nonresonant k) :
    Gamma (-k-1/2) / Gamma (-2*k-1) = (2:ℂ)^(2*k+2)*S / Gamma (-k) := by
  have h₁ : Gamma (-2*k-1) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    apply hk.1 (2*(n:ℤ)-2)
    push_cast
    linear_combination -2*h
  have h₂ : Gamma (-k) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    apply hk.1 (4*(n:ℤ))
    push_cast
    linear_combination -4*h
  have h := Gamma_mul_Gamma_add_half (-k-1/2)
  rw [show (-k-1/2)+1/2 = -k by ring,
    show 1-2*(-k-1/2) = 2*k+2 by ring,show 2*(-k-1/2) = -2*k-1 by ring] at h
  rw [div_eq_div_iff h₁ h₂,h,mul_assoc,mul_comm (Gamma (-2*k-1))]
  rfl

theorem pairPower (k : ℂ) :
    (2:ℂ)^(2*k+5)*(2:ℂ)^(2*k+2) = 128*(16:ℂ)^k := by
  rw [← cpow_add _ _ (by norm_num),show 2*k+5+(2*k+2) = 7+4*k by ring,
    cpow_add _ _ (by norm_num),four,cpow_ofNat]
  norm_num

theorem radialPower (k : ℂ) :
    (4:ℂ)^(w₃ k) * (2:ℂ)^(9+4*k) * (6:ℂ)^(2*k+1) *
      (2:ℂ)^(-k-2) * (2:ℂ)^(2*k+2) = 3 * (18:ℂ)^k := by
  have he : (2:ℂ)^k*(18:ℂ)^k = (36:ℂ)^k := by
    simpa [show (2:ℂ)*18 = 36 by norm_num] using AbsoluteGamma.pow_mul (a := 2) (b := 18) (by norm_num) (by norm_num) k
  rw [← two,mul_right_comm _ ((6:ℂ)^(2*k+1)),mul_right_comm _ ((6:ℂ)^(2*k+1)),
    ← cpow_add _ _ (by norm_num),← cpow_add _ _ (by norm_num),← cpow_add _ _ (by norm_num),
    show 2*w₃ k+(9+4*k)+(-k-2)+(2*k+2) = -k-1 by unfold w₃;ring,
    cpow_sub _ _ (by norm_num),cpow_neg,cpow_one,cpow_add _ _ (by norm_num),six,cpow_one,← he]
  have h : (2:ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  field_simp
  ring

end Cue.AbsoluteBeta
