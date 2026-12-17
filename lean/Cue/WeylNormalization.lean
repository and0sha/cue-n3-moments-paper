import Cue.WeylIBP

/-! # The exact angular normalization

The flat recursion gives the four elementary moments entering the
discriminant. In units of cube volume they are 3, 6, 6 and 15. -/
noncomputable section
namespace Cue.WeylNormalization
open Complex Torus MeasureTheory WeylCoordinates WeylWords WeylModel WeylIBP Set
open AngleCubic (mass)
open ZeroLocus (Angles)
open scoped Real ComplexConjugate

abbrev m := table flatData
def size := (2*(π:ℂ))^3

theorem volume_eq : m 0 0 0 0 = size := by
  change (∫ t, word 0 0 0 0 (T (0,t)) (D (0,t)) ∂flatMeasure) = size
  simp only [word,pow_zero,integral_const,Complex.real_smul,mul_one]
  rw [Measure.real_def,flatMeasure,Measure.restrict_apply_univ]
  let s := Icc (0:ℝ) (2*π)
  have hc : cube = s ×ˢ (s ×ˢ s) := by
    unfold cube s
    rw [Icc_prod_Icc,Icc_prod_Icc]
    rfl
  rw [hc]
  change (↑(((volume : Measure ℝ).prod (volume.prod volume)) (s ×ˢ (s ×ˢ s))).toReal:ℂ) = _
  simp only [s,Measure.prod_prod,Real.volume_Icc,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2*π),ofReal_mul,ofReal_ofNat,size]
  ring

theorem one : m 1 1 0 0 = 3*size := by
  have h := WeylIBP.loop 0 1 0 0
  norm_num at h
  linear_combination h/6 + 3*volume_eq

theorem three : m 3 0 0 1 = 6*size := by
  have h := WeylIBP.loop 2 0 0 1
  norm_num at h
  rw [WeylModel.cancel flatData 1 1 0 0] at h
  linear_combination h/12 + 2*one

theorem three_star : m 0 3 1 0 = 6*size := by
  have h := WeylModel.star flatData 3 0 0 1
  change conj (m 3 0 0 1) = _ at h
  rw [three] at h
  simpa only [size,map_mul,map_pow,map_ofNat,conj_ofReal] using h.symm

theorem two : m 2 2 0 0 = 15*size := by
  have h := WeylIBP.loop 1 2 0 0
  norm_num at h
  linear_combination h/12 + three_star + 3*one

def term (p q a b : ℕ) (t : Angles) := word p q a b (T (0,t)) (D (0,t))

theorem weight (t : Angles) :
    mass (0,t) = 27*term 0 0 0 0 t + (-18)*term 1 1 0 0 t +
      4*term 3 0 0 1 t + 4*term 0 3 1 0 t + (-1)*term 2 2 0 0 t := by
  rw [density_eq]
  unfold density term word
  ring

theorem normalization : (∫ t, mass (0,t) ∂flatMeasure) = 6*size := by
  have h (p q a b : ℕ) (c : ℂ) : Integrable (fun t => c*term p q a b t) flatMeasure :=
    (WeylModel.integrable flatData p q a b).const_mul c
  have he (p q a b : ℕ) : (∫ t, term p q a b t ∂flatMeasure) = m p q a b := rfl
  have h₀ := h 0 0 0 0 27
  have h₁ := h 1 1 0 0 (-18)
  have h₂ := h 3 0 0 1 4
  have h₃ := h 0 3 1 0 4
  have h₄ := h 2 2 0 0 (-1)
  simp only [weight]
  rw [integral_add (((h₀.add'' h₁).add'' h₂).add'' h₃) h₄,
    integral_add ((h₀.add'' h₁).add'' h₂) h₃,integral_add (h₀.add'' h₁) h₂,integral_add h₀ h₁]
  simp only [integral_const_mul,he,volume_eq,one,three,three_star,two]
  ring

end Cue.WeylNormalization
