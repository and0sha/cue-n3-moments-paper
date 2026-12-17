import Cue.AbsoluteForm

/-! # Reflection to positive gamma arguments in the physical half-plane -/
noncomputable section
namespace Cue.AbsoluteReflect
open Complex EdgeFactors Cone AbsoluteGamma AbsoluteForm NoZeroTrig
open scoped Real
variable {k : ℂ}

theorem single (h : Nonresonant k) : (Gamma (-k))⁻¹ = -sin (π*k)/π*Gamma (k+1) := by
  have hs : sin (π*(-k)) = -sin (π*k) := by rw [mul_neg,sin_neg]
  rw [inv_reflect _ (by rw [hs];exact neg_ne_zero.mpr (sin_cos h).1),
    hs,show 1- -k = k+1 by ring]

theorem line (h : Nonresonant k) : (Gamma (-k-1))⁻¹ = sin (π*k)/π*Gamma (k+2) := by
  have hs : sin (π*(-k-1)) = sin (π*k) := by
    rw [show (π:ℂ)*(-k-1) = -(π*k+π) by ring,sin_neg,sin_add_pi,neg_neg]
  rw [inv_reflect _ (by rw [hs];exact (sin_cos h).1),
    hs,show 1-(-k-1) = k+2 by ring]

theorem halfLine (h : Nonresonant k) :
    (Gamma (-k-7/2))⁻¹ = cos (π*k)/π*Gamma (k+9/2) := by
  have hs : sin (π*(-k-7/2)) = cos (π*k) := by
    rw [show (π:ℂ)*(-k-7/2) = -(π*k+π/2+π+2*π) by ring,sin_neg,
      sin_add_two_pi,sin_add_pi,sin_add_pi_div_two,neg_neg]
  rw [inv_reflect _ (by rw [hs];exact (sin_cos h).2),
    hs,show 1-(-k-7/2) = k+9/2 by ring]

theorem fourth (h : Nonresonant k) :
    Gamma (-k-4) = π / (-sin (π*k) * Gamma (k+5)) := by
  have hs : sin (π*(-k-4)) = -sin (π*k) := by
    rw [show (π:ℂ)*(-k-4) = -(π*k+2*π+2*π) by ring,sin_neg,sin_add_two_pi,sin_add_two_pi]
  rw [reflect _ (by rw [hs];exact neg_ne_zero.mpr (sin_cos h).1),
    hs,show 1-(-k-4) = k+5 by ring]

theorem threeHalf (h : Nonresonant k) :
    Gamma (-k-5/2) = π / (-cos (π*k) * Gamma (k+7/2)) := by
  have hs : sin (π*(-k-5/2)) = -cos (π*k) := by
    rw [show (π:ℂ)*(-k-5/2) = -(π*k+π/2+2*π) by ring,sin_neg,
      sin_add_two_pi,sin_add_pi_div_two]
  rw [reflect _ (by rw [hs];exact neg_ne_zero.mpr (sin_cos h).2),
    hs,show 1-(-k-5/2) = k+7/2 by ring]

theorem threeFull (h : Nonresonant k) :
    Gamma (-3*k-5) = π / (sin (3*(π*k)) * Gamma (3*k+6)) := by
  have hs : sin (π*(-3*k-5)) = sin (3*(π*k)) := by
    rw [show (π:ℂ)*(-3*k-5) = -(3*(π*k)+π+2*π+2*π) by ring,sin_neg,
      sin_add_two_pi,sin_add_two_pi,sin_add_pi,neg_neg]
  rw [reflect _ (by rw [hs];exact sin3 h),
    hs,show 1-(-3*k-5) = 3*k+6 by ring]

theorem twoFull (h : Nonresonant k) :
    Gamma (-2*k-5/2) = π / (-cos (2*(π*k)) * Gamma (2*k+7/2)) := by
  have hs : sin (π*(-2*k-5/2)) = -cos (2*(π*k)) := by
    rw [show (π:ℂ)*(-2*k-5/2) = -(2*(π*k)+π/2+2*π) by ring,sin_neg,
      sin_add_two_pi,sin_add_pi_div_two]
  rw [reflect _ (by rw [hs];exact neg_ne_zero.mpr (cos2 h)),
    hs,show 1-(-2*k-5/2) = 2*k+7/2 by ring]

theorem fourFull (h : Nonresonant k) :
    Gamma (-2*k-9/2) = π / (-cos (2*(π*k)) * Gamma (2*k+11/2)) := by
  have hs : sin (π*(-2*k-9/2)) = -cos (2*(π*k)) := by
    rw [show (π:ℂ)*(-2*k-9/2) = -(2*(π*k)+π/2+2*π+2*π) by ring,sin_neg,
      sin_add_two_pi,sin_add_two_pi,sin_add_pi_div_two]
  rw [reflect _ (by rw [hs];exact neg_ne_zero.mpr (cos2 h)),
    hs,show 1-(-2*k-9/2) = 2*k+11/2 by ring]

end Cue.AbsoluteReflect
