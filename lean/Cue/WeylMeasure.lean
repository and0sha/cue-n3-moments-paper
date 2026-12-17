import Cue.WeylNormalization

/-! # A normalized angular probability with the Vandermonde density -/
noncomputable section
namespace Cue.WeylMeasure
open Complex Filter Set Torus MeasureTheory WeylCoordinates WeylWords WeylModel WeylIBP
open AngleCubic (mass)
open ZeroLocus (Angles)
open scoped Real NNReal ENNReal ComplexConjugate

def norm : ℝ := (6 * (2*π)^3)⁻¹
def w (a : Angles) : ℝ := norm * (mass (0,a)).re
def ρ (a : Angles) : ℝ≥0 := ⟨w a,by
  change 0 ≤ norm * ‖ZeroLocus.Δ (0,a)‖^2
  unfold norm
  positivity⟩

def ν := flatMeasure.withDensity (fun a => (ρ a:ℝ≥0∞))

theorem norm_pos : 0 < norm := by unfold norm;positivity

theorem cw : Continuous w :=
  continuous_const.mul ((continuous_re.comp AngleCubic.mass_nice.smooth.continuous).comp
    (continuous_const.prodMk continuous_id))

theorem measurable : Measurable ρ := (cw.subtype_mk _).measurable

theorem finite : IsFiniteMeasure ν := by
  have hi : Integrable w flatMeasure := flatData.integrable cw
  apply isFiniteMeasure_withDensity
  have he (t : Angles) : (ρ t:ℝ≥0∞) = ENNReal.ofReal (w t) :=
    ENNReal.ofReal_coe_nnreal.symm
  simp_rw [he]
  exact hi.lintegral_lt_top.ne

theorem carried : ∀ᵐ t ∂ν, t ∈ cube :=
  (ae_withDensity_iff measurable.coe_nnreal_ennreal).mpr
    (WeylIBP.carried.mono fun _ ht _ => ht)

def data : Model Angles :=
  ⟨ν,finite,cube,cube_compact,carried,fun t => T (0,t),fun t => D (0,t),
    ct,cd,fun t => normD (0,t)⟩

theorem coe_w (t : Angles) : (w t : ℂ) = (norm:ℂ)*mass (0,t) := by
  rw [w,ofReal_mul]
  rfl

theorem integral (f : Angles → ℂ) :
    (∫ t, f t ∂ν) = (norm:ℂ) * ∫ t, f t * mass (0,t) ∂flatMeasure := by
  rw [ν,integral_withDensity_eq_integral_toReal_smul measurable.coe_nnreal_ennreal
    (.of_forall fun _ => ENNReal.coe_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.coe_toReal,Complex.real_smul]
  change (w t:ℂ)*f t = _
  rw [coe_w]
  ring

theorem integrable (f : Angles → ℂ) :
    Integrable f ν ↔ Integrable (fun t => f t * mass (0,t)) flatMeasure := by
  rw [ν,integrable_withDensity_iff_integrable_smul measurable]
  have he : (fun t => ρ t • f t) = fun t => (norm:ℂ) * (f t * mass (0,t)) := by
    funext t
    rw [NNReal.smul_def,Complex.real_smul]
    change (w t:ℂ)*f t = _
    rw [coe_w]
    ring
  rw [he]
  have hn := ofReal_ne_zero.mpr norm_pos.ne'
  exact ⟨fun h => by simpa only [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    using h.const_mul (norm:ℂ)⁻¹,fun h => h.const_mul _⟩

theorem factor : (norm:ℂ) = (6*WeylNormalization.size)⁻¹ := by
  simp [norm,WeylNormalization.size]

theorem one : table data 0 0 0 0 = 1 := by
  change (∫ t, word 0 0 0 0 (T (0,t)) (D (0,t)) ∂ν) = 1
  rw [integral]
  simp only [word,pow_zero,one_mul,WeylNormalization.normalization,factor]
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold WeylNormalization.size
  field_simp

theorem phase (a b : ℕ) (h : a ≠ b) : table data 0 0 a b = 0 := by
  change (∫ t, word 0 0 a b (T (0,t)) (D (0,t)) ∂ν) = 0
  rw [integral]
  simp only [word,pow_zero,one_mul,WeylIBP.phase a b h,mul_zero]

theorem loop : Loop 16 (table data) := by
  apply WeylModel.loop
  intro p q a b
  change (∫ t, residual 16 p q a b (T (0,t)) (D (0,t)) ∂ν) = 0
  rw [integral,WeylIBP.cancel WeylDrift.weighted,mul_zero]

theorem relations : Relations (table data) :=
  ⟨WeylModel.star data,centre data one phase,loop⟩

end Cue.WeylMeasure
