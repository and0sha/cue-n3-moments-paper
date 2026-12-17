import Cue.AbsoluteFix

/-! # The radial coefficient in the notation of (4.4) -/
noncomputable section
namespace Cue.AbsoluteSecond
open Complex Cone AbsoluteForm AbsolutePositive AbsoluteGamma
open scoped Real

def secondExterior (k : ℂ) :=
  -(27*(Real.sqrt 3:ℂ)*(18:ℂ)^k)/(4*(π:ℂ)^(5/2:ℂ)) *
    (sin (π*k)^3/(cos (π*k)*sin (3*π*k))) *
    ((Gamma (k+1)^2*Gamma (k+2)*Gamma (k+4))/(Gamma (k+7/2)*Gamma (3*k+6)))

theorem power : (π:ℂ)^(5/2:ℂ) = (π:ℂ)^2*S := by
  have hh : (π:ℂ)^((1:ℂ)/2) = S := by
    rw [S,Real.sqrt_eq_rpow,ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [show (5/2:ℂ) = 2+1/2 by norm_num,cpow_add _ _ pn,hh,cpow_ofNat]

theorem constant : coefficient .radial = -(27*U)/(4*(π:ℂ)^(5/2:ℂ)) := by
  rw [power,coefficient,c₃,← sqS]
  have h := sn
  field_simp

theorem radial {k : ℂ} (hk : Nonresonant k) : B .radial k = secondExterior k := by
  rw [formula _ hk,constant,base,quotient,NoZeroTrig.T,secondExterior,U,mul_assoc 3 (π:ℂ)]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end Cue.AbsoluteSecond
