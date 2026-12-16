import Cue.FirstAsymptotic
import Cue.EdgeMellin

/-! # Control of the exterior moment up to the wall in a left half-plane -/
noncomputable section
namespace Cue.FirstWeight
open Complex hiding I
open Filter Set MeasureTheory EdgeWeak EdgeTranspose ResiduePhysical
open scoped Topology

theorem continuous {s : ℝ} (hs : 1 < s) (k : ℂ) : ContinuousAt (Physical.original k) s := by
  have h := (Exterior.moment_six k (neg_neg_of_pos (Real.log_pos hs))).continuousAt
  have hlog : ContinuousAt (fun u => -Real.log u) s :=
    (Real.continuousAt_log (by linarith : s ≠ 0)).neg
  have hp := hlog.rexp
  have hc := (Complex.continuousAt_ofReal_cpow_const (Real.exp (-Real.log s)) (2*k)
    (.inr (Real.exp_pos _).ne')).comp (f := fun y => Real.exp (-Real.log y)) hp
  have h₁ : (9:ℂ)^(-k) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have h₂ (u : ℝ) : (Real.exp u:ℂ)^(2*k) ≠ 0 := cpow_ne_zero_iff.mpr
    (.inl (ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  refine ((h.comp (f := fun u => -Real.log u) hlog).div ((continuousAt_const (y := (9:ℂ)^(-k))).mul hc)
    (mul_ne_zero h₁ (h₂ _))).congr ?_
  filter_upwards [lt_mem_nhds (show 0 < s by linarith)] with u hu
  simp only [Pi.div_apply,Pi.mul_apply,Function.comp_apply,Physical.moment_eq,neg_neg,Real.exp_log (show 0 < u from hu)]
  rw [div_eq_iff (mul_ne_zero h₁ (h₂ _)),mul_comm]

def scaled (b s : ℝ) := Physical.original b s * weight (sign false) (-(4*(b:ℂ)+9)) s

theorem limit {b : ℝ} (hb : b < -9/2) :
    Tendsto (scaled b) (𝓝[>] 1) (𝓝 (FirstAsymptotic.amplitude b)) := by
  have ht : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 1) (𝓝 1)).sub_const 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.mpr (show 1 < s from hs)
  refine ((FirstAsymptotic.limit (k := (b:ℂ)) hb).comp ht).congr' ?_
  filter_upwards with s
  simp [scaled,weight,EdgeSeq.t,sign,mul_comm]

theorem bounded {b : ℝ} (hb : b < -9/2) :
    ∃ C, ∀ s ∈ I false, ‖scaled b s‖ ≤ C := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhdsWithin_iff.mp
    ((limit hb).norm.eventually (gt_mem_nhds (lt_add_one ‖FirstAsymptotic.amplitude b‖)))
  have hc : ContinuousOn (scaled b) (Icc (1+δ/2) (7/4)) := by
    intro s hs
    have hs' : 1 < s := by linarith [hs.1]
    apply ((continuous hs' _).mul _).continuousWithinAt
    exact (smooth_weight _ (by simp [EdgeSeq.t,sign];linarith)).continuousAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C (‖FirstAsymptotic.amplitude b‖ + 1),fun s hs => ?_⟩
  norm_num [I,l,r,endpt,sign] at hs
  by_cases h : 1+δ/2 ≤ s
  · exact (hC s ⟨h,by linarith⟩).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact le_of_lt (he (show s ∈ Metric.ball 1 δ ∩ Ioi 1 from ⟨by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith,hs.1⟩))

theorem integrable {b : ℝ} (hb : b < -9/2) :
    IntegrableOn (fun s : ℝ => Physical.original b s * weight (sign false) (-(4*(b:ℂ)+9)) s)
      (I false) := by
  obtain ⟨C,hC⟩ := bounded hb
  have hc : ContinuousOn (scaled b) (I false) := by
    apply ContinuousOn.mul _ (wcont _ _)
    intro s hs
    exact (continuous (by norm_num [I,l,r,endpt,sign] at hs; exact hs.1) _).continuousWithinAt
  exact (integrableOn_const (C := C) (measure_Ioo_lt_top.ne)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ((ae false).mono hC)

end Cue.FirstWeight
