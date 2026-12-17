import Cue.AbsoluteForm

/-! # Special values used to compare the leading poles -/
noncomputable section
namespace Cue.AbsoluteSpecial
open Complex AbsoluteGamma AbsoluteForm
open scoped Real

theorem g_pos {x : ℂ} (h : 0 < x.re) : g x ≠ 0 :=
  inv_ne_zero (Gamma_ne_zero_of_re_pos h)

theorem g1 : g 1 = 1 := by simp [g]
theorem g2 : g 2 = 1 := by
  rw [show (2:ℂ) = 1+1 by norm_num,g,Gamma_add_one _ one_ne_zero,Gamma_one];norm_num

theorem g4 : g 4 = 1/6 := by
  have h := Gamma_nat_eq_factorial 3
  norm_num [Nat.factorial] at h
  norm_num [g,h]

theorem g5 : g 5 = 1/24 := by
  have h := Gamma_nat_eq_factorial 4
  norm_num [Nat.factorial] at h
  norm_num [g,h]

theorem g7 : g 7 = 1/720 := by
  have h := Gamma_nat_eq_factorial 6
  norm_num [Nat.factorial] at h
  norm_num [g,h]

theorem g12 : g (1/2) = S⁻¹ := by rw [g,half]
theorem g32 : g (3/2) = 2/S := by rw [g,three,inv_div]
theorem g52 : g (5/2) = 4/(3*S) := by
  have h := next (3/2)
  rw [g32,show (3/2:ℂ)+1 = 5/2 by norm_num] at h
  linear_combination -2/3*h

theorem g72 : g (7/2) = 8/(15*S) := by
  have h := next (5/2)
  rw [g52,show (5/2:ℂ)+1 = 7/2 by norm_num] at h
  linear_combination -2/5*h

theorem g92 : g (9/2) = 16/(105*S) := by
  have h := next (7/2)
  rw [g72,show (7/2:ℂ)+1 = 9/2 by norm_num] at h
  linear_combination -2/7*h

theorem g112 : g (11/2) = 32/(945*S) := by
  have h := next (9/2)
  rw [g92,show (9/2:ℂ)+1 = 11/2 by norm_num] at h
  linear_combination -2/9*h

theorem sqrtPower {x : ℝ} (hx : 0 < x) :
    (x:ℂ)^(-5/2:ℂ) = ((x:ℂ)^2 * (Real.sqrt x : ℂ))⁻¹ := by
  rw [show (-5/2:ℂ) = -(2+1/2) by norm_num,cpow_neg,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
    cpow_ofNat,Real.sqrt_eq_rpow,ofReal_cpow hx.le,ofReal_div,ofReal_one,ofReal_ofNat]

theorem power18 : (18:ℂ)^(-5/2:ℂ) = (972*V)⁻¹ := by
  have h := sqrtPower (by norm_num : (0:ℝ) < 18)
  rw [show (Real.sqrt 18) = 3*Real.sqrt 2 by
    rw [show (18:ℝ) = 3^2*2 by norm_num,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]] at h
  rw [ofReal_ofNat,ofReal_mul,ofReal_ofNat] at h
  rw [h,V]
  congr 1
  ring

theorem power16 : (16:ℂ)^(-5/2:ℂ) = 1/1024 := by
  have h := sqrtPower (by norm_num : (0:ℝ) < 16)
  rw [ofReal_ofNat,show Real.sqrt 16 = 4 by
    rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]] at h
  rw [h];norm_num

theorem c₂_eq : c₂ = 32*U*V/(9*π) := by
  have h : U*V = (9/2:ℂ) * (((2/3:ℝ)^(3/2:ℝ):ℝ):ℂ) := by
    simpa only [ofReal_mul,ofReal_div,ofReal_ofNat,U,V] using congrArg Complex.ofReal
      (show Real.sqrt 3 * Real.sqrt 2 = (9 / 2 : ℝ) * (2 / 3 : ℝ) ^ (3 / 2 : ℝ) by
        have hx : Real.sqrt (2 / 3) * Real.sqrt 3 = Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2/3)]
          norm_num
        rw [← hx,Real.rpow_div_two_eq_sqrt _ (by norm_num : (0:ℝ) ≤ 2/3),
          show Real.sqrt (2/3) ^ (3:ℝ) = Real.sqrt (2/3) ^ (3:ℕ) by simp]
        linear_combination Real.sqrt (2/3) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) -
          (9/2)*Real.sqrt (2/3) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3))
  have hp := pn
  rw [c₂,Cone.K,mul_assoc (32:ℂ),h]
  field_simp
  ring

end Cue.AbsoluteSpecial
