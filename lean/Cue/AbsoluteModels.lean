import Cue.AbsoluteBeta

/-! # Matching the two scaled faces to the split Mellin models -/
noncomputable section
namespace Cue.AbsoluteModels
open Complex Cone Mellin AbsoluteGamma AbsoluteBeta AbsoluteForm ResidueNormalized
open scoped Real
variable {k : ℂ}

theorem pair (hk : Nonresonant k) : B .pair k = pairValue false k := by
  change _ = pairFactor k * Jplus Gamma (w₂ k) (p k)
  symm
  calc
    _ = K * (2:ℂ)^(2*k+5) * Gamma (1/2)^2 * Gamma (3/2) *
        (Gamma (-k-1/2)/Gamma (-2*k-1)) *
        (Gamma (k+5/2)*Gamma (-2*k-5/2)) / (Gamma (-k)*Gamma (k+3)) := by
      unfold pairFactor transverse Jplus beta
      rw [show 1-w₂ k-p k = 3/2 by unfold w₂ p;ring,
        show 1/2+(-k-1/2) = -k by ring,show k+5/2+1/2 = k+3 by ring,
        show w₂ k+3/2 = -2*k-1 by unfold w₂;ring]
      unfold w₂
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by
      rw [common hk,half,three,AbsoluteForm.pair,c₂,← sqS,← show
        (2:ℂ)^(2*k+5)*(2:ℂ)^(2*k+2)/128 = (16:ℂ)^k by rw [pairPower];ring]
      simp only [div_eq_mul_inv,mul_inv]
      ring

theorem radial (hk : Nonresonant k) : B .radial k = radialValue false k := by
  change _ = radialFactor k * Jplus Gamma (w₃ k) (p k)
  symm
  calc
    _ = 1/2 * (4:ℂ)^(w₃ k) * D k * (6:ℂ)^(2*k+1) * (2:ℂ)^(-k-2) *
        Gamma (1/2) * Gamma (3/2) * (Gamma (-k-1/2)/Gamma (-2*k-1)) *
        (Gamma (-k-5/2)*Gamma (-3*k-5)*Gamma (k+4)) / (Gamma (-k)*Gamma (-k-1)) := by
      unfold radialFactor transverse angularFactor Jplus beta
      rw [show 1-w₃ k-p k = k+4 by unfold w₃ p;ring,
        show 1/2+(-k-1/2) = -k by ring,show -k-5/2+3/2 = -k-1 by ring,
        show w₃ k+(k+4) = -2*k-1 by unfold w₃;ring]
      unfold w₃
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by
      have h := radialPower k
      rw [common hk,half,three,AbsoluteForm.radial,c₃,D,U,← sqS,← show
        (4:ℂ)^(w₃ k) * (2:ℂ)^(9+4*k) * (6:ℂ)^(2*k+1) *
          (2:ℂ)^(-k-2) * (2:ℂ)^(2*k+2) / 3 = (18:ℂ)^k by rw [h];ring]
      have hn := sn
      simp only [div_eq_mul_inv,mul_inv]
      field_simp
      ring

end Cue.AbsoluteModels
