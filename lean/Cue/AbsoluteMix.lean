import Cue.AbsoluteBlend
import Cue.AbsoluteLine

/-! # Two-dimensional Cauchy integral

Combine the two denominators before translating the trace coordinate.
After integrating the radius the entire dependence on the auxiliary
parameter disappears. All uses of Fubini below have integrability proofs. -/
noncomputable section
namespace Cue.AbsoluteMix
open MeasureTheory Filter Set AbsoluteBlend
open scoped Real

abbrev ν : Measure ℝ := volume.restrict (Ioi 0)
abbrev μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod ν

def weight (a y : ℝ) := y^7 / ((1+(a+y)^2)*(1+(a-y)^2))^5

def core (t : ℝ) (q : ℝ × ℝ) :=
  630*t^4*(1-t)^4 * (q.2^7/(1+q.1^2+4*t*(1-t)*q.2^2)^10)

def shift (t : ℝ) (q : ℝ × ℝ) := core t (q.1 + (2*t-1)*q.2,q.2)

variable {t : ℝ}

theorem radius (ht : t ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    (∫ y, core t (a,y) ∂ν) = 5/2048 * AbsoluteLine.f a := by
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  simp only [core,ν]
  rw [integral_const_mul,AbsoluteRadius.integral (by positivity) (by positivity),AbsoluteLine.f]
  field_simp
  ring

theorem int_core (ht : t ∈ Ioo (0:ℝ) 1) : Integrable (core t) μ := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold core;fun_prop : AEStronglyMeasurable (core t) μ)).mpr
  constructor
  · filter_upwards with a
    apply Integrable.of_integral_ne_zero
    rw [radius ht]
    unfold AbsoluteLine.f
    positivity
  have h : Integrable AbsoluteLine.f := Integrable.of_integral_ne_zero
    (by rw [AbsoluteLine.integral];positivity)
  apply (h.const_mul (5/2048)).congr
  filter_upwards with a
  rw [← radius ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  rw [Real.norm_of_nonneg]
  simp only [core]
  positivity

theorem int_shift (ht : t ∈ Ioo (0:ℝ) 1) : Integrable (shift t) μ := by
  have h := int_core ht
  apply (integrable_prod_iff' (by apply Measurable.aestronglyMeasurable;unfold shift core;fun_prop :
    AEStronglyMeasurable (shift t) μ)).mpr
  constructor
  · filter_upwards [h.prod_left_ae] with y hy using hy.comp_add_right ((2*t-1)*y)
  apply h.norm.integral_prod_right.congr
  filter_upwards with y
  exact (integral_add_right_eq_self (μ := volume) (fun a => ‖core t (a,y)‖) ((2*t-1)*y)).symm

theorem each (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ q, shift t q ∂μ) = 315*π/524288 := by
  have h : (∫ q, shift t q ∂μ) = ∫ q, core t q ∂μ := by
    rw [integral_prod_symm _ (int_shift ht),integral_prod_symm _ (int_core ht)]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      integral_add_right_eq_self (μ := volume) (fun a => core t (a,y)) ((2*t-1)*y))
  rw [h,integral_prod _ (int_core ht)]
  simp_rw [radius ht]
  rw [integral_const_mul,AbsoluteLine.integral]
  ring

theorem undo (a y : ℝ) : (∫ t in Ioo (0:ℝ) 1, shift t (a,y)) = weight a y := by
  have he (t : ℝ) : shift t (a,y) = y^7 * g (1+(a+y)^2) (1+(a-y)^2) t := by
    have h : mix (1+(a+y)^2) (1+(a-y)^2) t =
        1+(a+(2*t-1)*y)^2+4*t*(1-t)*y^2 := by unfold mix;ring
    simp only [shift,core,g,h,div_eq_mul_inv,mul_assoc]
    ac_rfl
  simp_rw [he]
  rw [integral_const_mul,AbsoluteBlend.integral (by positivity) (by positivity),weight,mul_one_div]

abbrev σ₀ : Measure ℝ := volume.restrict (Ioo 0 1)

theorem finite : Integrable (fun p : ℝ × ℝ × ℝ => shift p.1 p.2) (σ₀.prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => shift p.1 p.2) := by
    unfold shift core
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with t ht using int_shift ht
  have hi : Integrable (fun _ => 315*π/524288) σ₀ := integrable_const _
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with t ht
  rw [← each ht]
  apply integral_congr_ae
  have hp : ∀ᵐ q ∂μ, (0:ℝ) < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hp] with q hy'
  rw [Real.norm_of_nonneg]
  simp only [shift,core]
  positivity

theorem value :
    (∫ a : ℝ, ∫ y in Ioi (0:ℝ), weight a y) = 315*π/524288 := by
  have h := finite
  have hh : Integrable (fun p : ℝ × ℝ => weight p.1 p.2) μ := by
    apply h.integral_prod_right.congr
    filter_upwards with p using undo p.1 p.2
  rw [← integral_prod _ hh]
  calc
    _ = ∫ x, shift x.1 x.2 ∂σ₀.prod μ := by
      rw [integral_prod_symm _ h]
      exact integral_congr_ae (Eventually.of_forall fun x => (undo x.1 x.2).symm)
    _ = ∫ _t in Ioo (0:ℝ) 1, 315*π/524288 := by
      rw [integral_prod _ h]
      exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => each ht)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioo];norm_num

end Cue.AbsoluteMix
