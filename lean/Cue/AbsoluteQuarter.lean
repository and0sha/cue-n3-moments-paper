import Cue.AbsoluteCoalesce

/-! # The pair branch meets the constant solution at k = -5/4 -/
noncomputable section
namespace Cue.AbsoluteQuarter
open Complex AbsoluteGamma AbsoluteForm AbsoluteSpecial Endpoint CompleteAbsolute
open scoped Real
attribute [local fun_prop] AbsoluteForm.entire

def d := 16*U/(27*(π:ℂ)^2)

theorem nz : d ≠ 0 := by
  have h := un
  have h' := pn
  simp [d,h,h']

theorem power : (16:ℂ)^(-5/4:ℂ) = 1/32 := by
  have h := AbsoluteGamma.four (-5/4)
  rw [← h,show (4:ℂ)*(-5/4) = -5 by norm_num,cpow_neg,cpow_ofNat]
  norm_num

theorem product : g (5/4) * g (7/4) = 8*V/(3*π) := by
  have hh : sin ((π:ℂ)/4) = V/2 := by
    simpa only [ofReal_div,ofReal_ofNat,ofReal_sin,V] using
      congrArg Complex.ofReal Real.sin_pi_div_four
  have h : g (1/4) * g (3/4) = (V/2)/π := by
    rw [g,g,← mul_inv,show (3/4:ℂ) = 1-1/4 by norm_num,Gamma_mul_Gamma_one_sub,
      inv_div,show (π:ℂ)*(1/4) = π/4 by ring,hh]
  rw [AbsoluteForm.next (1/4),AbsoluteForm.next (3/4),
    show (1/4:ℂ)+1 = 5/4 by norm_num,show (3/4:ℂ)+1 = 7/4 by norm_num] at h
  linear_combination (16/3)*h

def H (z : ℂ) := -2 * g (z+5/2) * g (-2*z-3/2)

theorem at_center : P .pair (-5/4) = (-d/2) * H (-5/4) := by
  have hp := pn
  simp only [P,power,c₂_eq,H]
  norm_num [g1,d]
  rw [pow_two (g (5/4)),← mul_assoc _ (g (5/4)) (g (5/4)),
    mul_assoc _ (g (5/4)) (g (7/4)),product]
  field_simp
  rw [sqV]
  ring

theorem residue : HasResidue (exterior .pair) (-5/4) (-d/2) := by
  apply ExteriorCancellation.simple (F := H) (by unfold H;fun_prop) _ at_center
  · intro z
    simp only [Q,H]
    rw [AbsoluteForm.next (-2*z-5/2),show -2*z-5/2+1 = -2*z-3/2 by ring]
    ring
  unfold H
  exact mul_ne_zero (mul_ne_zero (by norm_num) (g_pos (by norm_num))) (g_pos (by norm_num))

end Cue.AbsoluteQuarter
