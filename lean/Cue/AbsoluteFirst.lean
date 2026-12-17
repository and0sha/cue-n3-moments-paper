import Cue.AbsoluteRational
import Cue.AbsoluteRatio

/-! # The unscaled coefficient in the notation of (4.3) -/
noncomputable section
namespace Cue.AbsoluteFirst
open Complex Cone Mellin AbsoluteForm AbsolutePositive AbsoluteGamma
open AbsoluteRational AbsoluteRatio
open scoped Real

theorem triple {k : ℂ} (hk : Nonresonant k) : B .triple k = firstExterior k := by
  symm
  calc
    _ = 81 * U / (128*(π:ℂ)^2) * ((9:ℂ)^k*(2:ℂ)^(-2*k-5)) *
        (R k * (Gamma (k+5/2)*Gamma (k+3))) / Gamma (2*k+11/2) * tan (2*π*k) := by
      rw [firstExterior,duplication hk,R,U]
      ring
    _ = _ := by
      rw [power,rational hk,formula _ hk,coefficient,c₄,base,quotient,
        NoZeroTrig.T,tan_eq_sin_div_cos,mul_assoc 2 (π:ℂ)]
      simp only [div_eq_mul_inv,mul_inv,inv_inv]
      ring

end Cue.AbsoluteFirst
