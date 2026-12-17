import Cue.Physical
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The derivative is nonzero at almost every angle triple

The evaluation point can be any complex number. Fixing two roots
different from it leaves at most one possible value of the third root.
Only the inverse image of a point under the circle map is needed. -/
noncomputable section
namespace Cue.AngleZero
open Complex MeasureTheory Set Filter ZeroLocus

theorem unit_ae (z : ℂ) : ∀ᵐ t : ℝ, x 0 t ≠ z := by
  have hi : Function.Injective (fun t : ℝ => (t:ℂ) * I) :=
    fun _ _ h => ofReal_injective (mul_right_cancel₀ I_ne_zero h)
  have hc := (countable_singleton z).preimage_cexp.preimage hi
  rw [ae_iff]
  simpa [x,preimage] using hc.measure_zero volume

theorem fixed (z : ℂ) {a b : ℝ} (ha : x 0 a ≠ z) (hb : x 0 b ≠ z) :
    ∀ᵐ t : ℝ, deriv (Physical.cubic (a,b,t)) z ≠ 0 := by
  let u := z - x 0 a
  let v := z - x 0 b
  filter_upwards [unit_ae (z + u*v/(v+u))] with t ht
  rw [(Physical.cubic_deriv _ _).deriv]
  intro h
  have he : (x 0 t-z)*(v+u) = u*v := by
    simp only [e₁,e₂,x₁,x₂,x₃] at h
    unfold u v
    linear_combination -h
  have hn : v+u ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at he
    exact mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm) he.symm
  apply ht
  rw [← he,mul_div_cancel_right₀ _ hn]
  ring

theorem angular (z : ℂ) : ∀ᵐ a : Angles, deriv (Physical.cubic a) z ≠ 0 := by
  have hc : Continuous (fun a : Angles => deriv (Physical.cubic a) z) := by
    simp_rw [(Physical.cubic_deriv _ _).deriv]
    unfold e₁ e₂ x₁ x₂ x₃ x
    fun_prop
  have hm : MeasurableSet {a : Angles | deriv (Physical.cubic a) z ≠ 0} :=
    (isClosed_eq hc continuous_const).measurableSet.compl
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [unit_ae z] with a ha
  have hm' : MeasurableSet {p : ℝ × ℝ | deriv (Physical.cubic (a,p)) z ≠ 0} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.ae_prod_iff_ae_ae hm']
  exact (unit_ae z).mono fun _ hb => fixed z ha hb

end Cue.AngleZero
