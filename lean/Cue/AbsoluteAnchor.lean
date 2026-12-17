import Cue.AbsolutePlane
import Cue.AbsoluteMix
import Cue.FirstNonzero

/-! # Computing the physical exterior amplitude at k = -5

The dilation theorem uses t = s-1. The last factor of 2^11 converts
the radial scale in that theorem to the scale of the Frobenius basis. -/
noncomputable section
namespace Cue.AbsoluteAnchor
open ZeroLocus hiding weight
open FirstBound AbsoluteLinear AbsolutePlane FirstCenter AbsoluteMix
open Real Set MeasureTheory

def H (p : Angles) := power (-5) frozen (T p)

theorem polar (a y φ : ℝ) :
    y • H (a,polarCoord.symm (y,φ)) =
      (108/9^5 : ℂ) * ((weight a y * sin (3*φ)^2 : ℝ) : ℂ) := by
  change y • power (-5) frozen (X a y φ) = _
  rw [power,squared,AbsolutePlane.vandermonde,Complex.cpow_neg,Complex.cpow_ofNat,Complex.real_smul]
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  generalize ((1+(a+y)^2 : ℝ) : ℂ) = A
  generalize ((1+(a-y)^2 : ℝ) : ℂ) = B
  simp only [mul_pow,div_eq_mul_inv,mul_inv]
  ring

theorem section_value (a : ℝ) :
    (∫ p : ℝ × ℝ, H (a,p)) =
      (108/9^5 : ℂ) * (((∫ y in Ioi (0:ℝ), weight a y)*π : ℝ) : ℂ) := by
  rw [← integral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
  have he (p : ℝ × ℝ) : p.1 • H (a,polarCoord.symm p) =
      (108/9^5 : ℂ) * ((weight a p.1 * sin (3*p.2)^2 : ℝ) : ℂ) := polar _ _ _
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,integral_prod_mul (weight a)
    (fun x => sin (3*x)^2),angular]

theorem frozen_value :
    (∫ p, power (-5) frozen p) =
      ((6*√3:ℝ):ℂ) * ((108/9^5:ℂ) * ((315*π/524288 * π:ℝ):ℂ)) := by
  have he := AbsoluteLinear.change (power (-5) frozen)
  change _ = _ * ∫ p, H p at he
  have hp := FirstLimit.positive (b := -5) (by norm_num)
  rw [Complex.ofReal_neg,Complex.ofReal_ofNat,he] at hp
  have hi : Integrable H := by
    apply Integrable.of_integral_ne_zero
    exact fun hz => by simp [hz] at hp
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hi
  rw [he,Measure.volume_eq_prod ℝ (ℝ × ℝ),integral_prod _ hi]
  simp_rw [section_value]
  rw [integral_const_mul,integral_complex_ofReal,integral_mul_const,AbsoluteMix.value]

theorem value : FirstAsymptotic.amplitude (-5) = 35*((√3:ℝ) : ℂ)/(124416*(π:ℂ)) := by
  rw [FirstAsymptotic.amplitude,show -(4*(-5:ℂ)+9) = 11 by norm_num,Complex.cpow_ofNat,
    frozen_value,C]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem numerator :
    EdgeResidue.numerator false 26 (-5) 11 =
    EdgeFactors.tailProd .triple 26 (-5) 11 * (35*((√3:ℝ) : ℂ)/(124416*(π:ℂ))) := by
  rw [FirstNonzero.normalization 26 (by decide),value]

end Cue.AbsoluteAnchor
