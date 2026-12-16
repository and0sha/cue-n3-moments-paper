import Cue.PairScaled
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Local integrability of transverse complex powers -/
noncomputable section
namespace Cue.PairNextDisk

open Set Filter MeasureTheory Metric

theorem interval {a R : ℝ} (ha : -1 < a) (_hr : 0 < R) :
    IntegrableOn (fun x : ℝ => |x|^a) (Icc (-R) R) := by
  have h : IntervalIntegrable (fun x : ℝ => x^a) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hr' : IntegrableOn (fun x : ℝ => |x|^a) (Icc 0 R) := by
    apply ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h.1).congr_fun _ measurableSet_Icc
    intro x hx
    simp only [abs_of_nonneg hx.1]
  have hl : IntervalIntegrable (fun x : ℝ => (-x)^a) volume (-R) 0 := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => x^a) (a := 0) (b := R)).mp h |>.symm
  have hl' : IntegrableOn (fun x : ℝ => |x|^a) (Icc (-R) 0) := by
    apply ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hl.1).congr_fun _ measurableSet_Icc
    intro x hx
    simp only [abs_of_nonpos hx.2]
  refine (hl'.union hr').mono_set ?_
  intro x hx
  exact (le_total x 0).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)

theorem axes : ∀ᵐ z : ℂ, z.re ≠ 0 ∧ z.im ≠ 0 := by
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  have hp : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 ∧ z.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae hz).and (Measure.quasiMeasurePreserving_snd.ae hz)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

theorem product {a R : ℝ} (ha : -1 < a) (hr : 0 < R) :
    IntegrableOn (fun z : ℂ => |z.re|^a * |z.im|^a) (closedBall 0 R) := by
  let S := Icc (-R) R
  have hs := interval ha hr
  have h : IntegrableOn (fun z : ℝ × ℝ => |z.1|^a*|z.2|^a) (S ×ˢ S) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hs hs
  have h' := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr h
  refine h'.mono_set ?_
  intro z hz
  have hn : ‖z‖ ≤ R := by simpa [mem_closedBall] using hz
  exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hn),
    abs_le.mp ((Complex.abs_im_le_norm z).trans hn)⟩

/-- The pair singularity is locally absolutely integrable on the
whole half-plane Re k > -1, even while the exponent is nonreal. -/
theorem integrable {k : ℂ} {R : ℝ} (hk : -1 < k.re) (hr : 0 < R) :
    IntegrableOn (fun z : ℂ => ((‖z‖^2 : ℝ) : ℂ)^k) (closedBall 0 R) := by
  have hm : Measurable (fun z : ℂ => ((‖z‖^2 : ℝ) : ℂ)^k) := by fun_prop
  have hz : ∀ᵐ z : ℂ, ‖((‖z‖^2 : ℝ) : ℂ)^k‖ = (‖z‖^2)^k.re := by
    have h : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h] with z h
    exact Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos (norm_pos_iff.mpr h)) _
  rcases le_or_gt 0 k.re with hl|hl
  · have hc : Continuous (fun z : ℂ => (‖z‖^2)^k.re) :=
      (Real.continuous_rpow_const hl).comp (continuous_norm.pow 2)
    apply (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono'
      hm.aestronglyMeasurable
    exact (ae_restrict_of_ae hz).mono fun z he => he.le
  · apply (product hk hr).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hz,ae_restrict_of_ae axes] with z he ha
    rw [he, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    refine Real.rpow_le_rpow_of_nonpos
      (mul_pos (abs_pos.mpr ha.1) (abs_pos.mpr ha.2)) ?_ hl.le
    rw [sq]
    exact mul_le_mul (Complex.abs_re_le_norm z)
      (Complex.abs_im_le_norm z) (abs_nonneg _) (norm_nonneg _)

end Cue.PairNextDisk
