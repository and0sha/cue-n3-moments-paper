import Cue.AbsoluteReflect

/-! # The common trigonometric form of the exterior factors -/
noncomputable section
namespace Cue.AbsolutePositive
open Complex EdgeFactors Cone AbsoluteGamma AbsoluteForm NoZeroTrig AbsoluteReflect
open scoped Real
variable {k : ℂ}

def coefficient : Face → ℂ
  | .triple => c₄/(2*π)
  | .radial => -c₃/π
  | .pair => -c₂/π

def base : Face → ℂ
  | .triple => 9/4
  | .radial => 18
  | .pair => 16

def quotient : Face → ℂ → ℂ
  | .triple => fun z => Gamma (z+1)^2 * Gamma (z+9/2) / (Gamma (z+5)*Gamma (2*z+11/2))
  | .radial => fun z => Gamma (z+1)^2 * Gamma (z+2) * Gamma (z+4) /
      (Gamma (z+7/2)*Gamma (3*z+6))
  | .pair => fun z => Gamma (z+1)^2 * Gamma (z+5/2) / (Gamma (z+3)*Gamma (2*z+7/2))

theorem formula (f : Face) (h : Nonresonant k) :
    B f k = coefficient f * (base f)^k * quotient f k / T f k := by
  have hp := pn
  have hs := (sin_cos h).1
  cases f with
  | triple =>
    rw [AbsoluteForm.triple,fourFull h,fourth h,coefficient,base,quotient,T,
      div_eq_mul_inv _ (Gamma (-k)^2*Gamma (-k-7/2)),mul_inv _ (Gamma (-k-7/2)),halfLine h]
    simp only [sin_two_mul,div_eq_mul_inv,mul_inv,← inv_pow,inv_inv,single h,inv_neg]
    field_simp
  | radial =>
    rw [AbsoluteForm.radial,threeHalf h,threeFull h,coefficient,base,quotient,T]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow,inv_inv,single h,line h,inv_neg]
    field_simp
  | pair =>
    rw [AbsoluteForm.pair,twoFull h,coefficient,base,quotient,T]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow,inv_inv,single h,inv_neg]
    field_simp

end Cue.AbsolutePositive
