import Cue.WallTrace

/-! # Angular null sets at every fixed interior radius -/
noncomputable section
namespace Cue.BasisZero
open WallMonotone PairChart MeasureTheory Set Filter Complex Physical WeylAE
open ZeroLocus hiding D B
open scoped Topology

theorem unit_ae (c : ℂ) : ∀ᵐ x : ℝ, unit x ≠ c := by
  have hi : Function.Injective (fun x : ℝ => (x:ℂ) * I) :=
    fun _ _ h => ofReal_injective (mul_right_cancel₀ I_ne_zero h)
  have hc := (countable_singleton c).preimage_cexp.preimage hi
  rw [ae_iff]
  simpa [unit_exp,preimage] using hc.measure_zero volume

theorem fixed {s : ℝ} (hs : s < 1) (a b : ℝ) :
    ∀ᵐ x : ℝ, B s (a,b,x) ≠ 0 := by
  let r := Real.sqrt s
  let u := (r:ℂ)-unit a
  let v := (r:ℂ)-unit b
  have hr : r < 1 := by unfold r;exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa)
  have ne (x : ℝ) : (r:ℂ)-unit x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh := congrArg norm h
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),unit_norm] at hh
    exact hr.ne hh
  filter_upwards [unit_ae (r + u*v/(v+u))] with x hx
  rw [B,deriv_norm,cubic_eq]
  apply pow_ne_zero _ (norm_ne_zero_iff.mpr _)
  change E u v ((r:ℂ)-unit x) ≠ 0
  intro h
  have he : (unit x - r)*(v+u) = u*v := by unfold E at h;linear_combination -h
  have hne : v+u ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at he
    exact mul_ne_zero (ne a) (ne b) he.symm
  apply hx
  rw [← he,mul_div_cancel_right₀ _ hne]
  ring

theorem angular {s : ℝ} (hs : s < 1) : ∀ᵐ a, B s a ≠ 0 := by
  have hm : MeasurableSet {a | B s a ≠ 0} :=
    (isClosed_eq (WallTrace.continuous_slice s) continuous_const).measurableSet.compl
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ,Measure.ae_prod_iff_ae_ae hm]
  refine Eventually.of_forall fun a => ?_
  have hm' : MeasurableSet {p : ℝ × ℝ | B s (a,p) ≠ 0} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.ae_prod_iff_ae_ae hm']
  exact Eventually.of_forall (fixed hs a)

end Cue.BasisZero
