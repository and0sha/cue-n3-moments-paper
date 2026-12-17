import Cue.AbsoluteGamma
import Cue.AbsoluteThirds

/-! # Multiplication formulas at the three shifted gamma arguments -/
noncomputable section
namespace Cue.AbsoluteMultiply
open Complex AbsoluteGamma
open scoped Real

variable {k : ℂ}

theorem double_rate (k x : ℂ) (h : 0 < (2*k+2*x).re) :
    (4:ℂ)^k * (Gamma (k+x)*Gamma (k+(x+1/2))/Gamma (2*k+2*x)) =
      (2:ℂ)^(1-2*x)*S := by
  have hn := Gamma_ne_zero_of_re_pos h
  rw [← add_assoc k x,Gamma_mul_Gamma_add_half,show 2*(k+x) = 2*k+2*x by ring,
    show 1-(2*k+2*x) = (1-2*x)-2*k by ring,cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0),
    two,S]
  have h₄ : (4:ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  field_simp
  exact div_self (by rwa [mul_add])

theorem third_rate (hk : -1 < k.re) :
    (27:ℂ)^k * (Gamma (k+2)*Gamma (k+7/3)*Gamma (k+8/3)/Gamma (3*k+6)) =
      (AbsoluteThirds.C:ℂ)/3^5 := by
  have hn := Gamma_ne_zero_of_re_pos (show 0 < (3*k+6).re by norm_num;linarith)
  have h := AbsoluteThirds.triplication (3*k+6)
  rw [show (3*k+6)/3 = k+2 by ring,show (3*k+6+1)/3 = k+7/3 by ring,
    show (3*k+6+2)/3 = k+8/3 by ring,show 1-(3*k+6) = -5-3*k by ring,
    cpow_sub _ _ (by norm_num : (3:ℂ) ≠ 0),cpow_neg,cpow_ofNat,
    show (3:ℂ)^(3*k) = (27:ℂ)^k by convert natCast_cpow_natCast_mul 3 3 k using 1;norm_num] at h
  have hp : (27:ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [h]
  field_simp

end Cue.AbsoluteMultiply
