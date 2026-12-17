import Cue.AbsoluteLinear

/-! # The frozen cubic in polar coordinates -/
noncomputable section
namespace Cue.AbsolutePlane
open ZeroLocus hiding D
open FirstBound AbsoluteLinear Real Set MeasureTheory

def X (a y φ : ℝ) := T (a,y*cos φ,y*sin φ)

theorem horizontal (a y φ : ℝ) :
    (D frozen (X a y φ)).re = 3*(1-a^2+y^2) ∧
    (D frozen (X a y φ)).im = -6*a := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [D,second,X,T,frozen,-Complex.ofReal_sin,-Complex.ofReal_cos,Complex.mul_re,Complex.mul_im]
  constructor
  · linear_combination y^2 * sin φ^2 * h + 3*y^2 * Real.sin_sq_add_cos_sq φ
  · ring

theorem squared (a y φ : ℝ) :
    ‖D frozen (X a y φ)‖ ^ 2 = 9*((1+(a+y)^2)*(1+(a-y)^2)) := by
  rw [Complex.sq_norm,Complex.normSq_apply,(horizontal _ _ _).1,(horizontal _ _ _).2]
  ring

theorem differences (a y φ : ℝ) :
    (V frozen (X a y φ)).re = 0 ∧
    (V frozen (X a y φ)).im = 6*√3*y^3*sin (3*φ) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [V,gap,X,T,frozen,-Complex.ofReal_sin,-Complex.ofReal_cos,Complex.mul_re,Complex.mul_im,sin_three_mul]
  linear_combination -2*√3*y^3*sin φ^3*h + 18*√3*y^3*sin φ*Real.sin_sq_add_cos_sq φ

theorem vandermonde (a y φ : ℝ) :
    ‖V frozen (X a y φ)‖^2 = 108*y^6*sin (3*φ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,(differences _ _ _).1,(differences _ _ _).2]
  linear_combination 36*y^6*sin (3*φ)^2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem angular : (∫ φ in Ioo (-π) π, sin (3*φ)^2) = π := by
  let F := fun x : ℝ => x/2-sin (6*x)/12
  have hd (x : ℝ) : HasDerivAt F (sin (3*x)^2) x := by
    have d := hasDerivAt_id' x
    apply ((d.div_const 2).sub (((d.const_mul 6).sin).div_const 12)).congr_deriv
    rw [show (6:ℝ)*x = 2*(3*x) by ring,cos_two_mul]
    linear_combination -Real.sin_sq_add_cos_sq (3*x)
  have h₆ : sin (6*π) = 0 := by simpa using Real.sin_nat_mul_pi 6
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => sin (3*x)^2)).intervalIntegrable _ _)]
  simp only [F,mul_neg,sin_neg,h₆]
  ring

end Cue.AbsolutePlane
