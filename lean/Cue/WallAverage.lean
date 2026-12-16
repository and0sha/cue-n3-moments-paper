import Cue.FirstWeight
import Cue.WallInside
import Cue.WallSharp
import Cue.WallComplex
import Cue.WallMean

/-! # A quantitative interior trace for complex parameters
A real negative moment controls the norm of the complex difference.
The rate below is a mean asymptotic, valid without pointwise
regularity on exceptional interior radii. -/
noncomputable section
namespace Cue.WallAverage
open WallInside WallDifference MeasureTheory Set Filter Asymptotics
open scoped Topology

abbrev U := Ioo (0:ℝ) (1/16)

variable {k : ℂ} {α : ℝ}

theorem measurable_gap (hk : -1 < k.re) :
    AEStronglyMeasurable (gap k) (volume.restrict U) := by
  have hi : IntegrableOn (diff k) (Ioi 0) := by
    have h := (value hk (w := 1) (by norm_num)).1
    simpa only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul] using h
  exact (hi.mono_set (show U ⊆ Ioi (0:ℝ) from fun _ h => h.1)).aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => near _ h.2)

theorem gap_bound (hk : -1 < k.re) (ha : 0 < α) (ha' : α < 1)
    (ha'' : α < 2*k.re + 5/2) :
    IntegrableOn (fun t : ℝ => t^(-1-α) * ‖gap k t‖) U := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show max (-1) ((α-5/2)/2) < min 0 k.re by
    rw [max_lt_iff,lt_min_iff,lt_min_iff];constructor <;> constructor <;> linarith)
  obtain ⟨hl,hl'⟩ := max_lt_iff.mp hb
  obtain ⟨hu,hu'⟩ := lt_min_iff.mp hb'
  obtain ⟨C,hC⟩ := WallComplex.compare hl hu hu'
  have hh : α < edge (b:ℂ) := lt_min ha' (by rw [Complex.ofReal_re]; linarith)
  have hi := (absolute hl hu ha hh).mono_set (show U ⊆ Ioi (0:ℝ) from fun _ h => h.1)
  apply (hi.const_mul |C|).mono' (((measurable_id.pow_const _).aestronglyMeasurable).mul
    (measurable_gap hk).norm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae_restrict_of_subset
    (show U ⊆ Ioo 0 (1/4) from Ioo_subset_Ioo_right (by norm_num)) hC] with t ht he
  rw [Pi.mul_apply,id_eq,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)),
    mul_left_comm,near b ht.2]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1.le _)
  apply he.trans
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

theorem mean_gap (hk : -1 < k.re) (ha : 0 < α) (ha' : α < 1)
    (ha'' : α < 2*k.re + 5/2) :
    (fun h : ℝ => ∫ t in Ioo 0 h, ‖Physical.original k (1-t) - Physical.original k (1+4*t)‖)
      =o[𝓝[>] 0] fun h => h^(1+α) :=
  WallMean.mean ha (by norm_num : (0:ℝ)<1/16) (gap_bound hk ha ha' ha'')

theorem outer_bound (hk : -1 < k.re) (ha : 0 < α) (ha' : α < 1)
    (ha'' : α < 2*(k.re + 1)) :
    IntegrableOn (fun t : ℝ => t^(-1-α) * ‖Physical.original k (1+4*t) - Physical.original k 1‖) U := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min ha' ha'')
  obtain ⟨C,hC⟩ := WallSharp.holder hk (ha.trans hβ) (lt_min_iff.mp hβ').1.le (lt_min_iff.mp hβ').2
  have hi : IntegrableOn (fun t : ℝ => t^(-1-α+β)) U :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1/16)).mpr (by linarith)
  have hc : ContinuousOn (fun t : ℝ => Physical.original k (1+4*t)) U := by
    intro t ht
    exact ((FirstWeight.continuous (by linarith [ht.1] : 1 < 1+4*t) k).comp
      (f := fun x : ℝ => 1+4*x) (by fun_prop)).continuousWithinAt
  apply (hi.const_mul (C * (4:ℝ)^β)).mono' ((measurable_id.pow_const _).aestronglyMeasurable.mul
    ((hc.sub continuousOn_const).norm.aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have H := hC (1+4*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 1 (by simp)
  rw [add_sub_cancel_left,abs_of_pos (by linarith [ht.1] : 0 < 4*t),
    Real.mul_rpow (by norm_num) ht.1.le] at H
  rw [Pi.mul_apply,id_eq,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)),Real.rpow_add ht.1]
  exact (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq (by ring)

theorem weighted (hk : -1 < k.re) (ha : 0 < α) (ha' : α < 1)
    (ha'' : α < 2*(k.re + 1)) :
    IntegrableOn (fun t : ℝ => t^(-1-α) * ‖Physical.original k (1-t) - Physical.original k 1‖) U := by
  have hg := gap_bound hk ha ha' (by linarith)
  have ho := outer_bound hk ha ha' ha''
  have hc : ContinuousOn (fun t : ℝ => Physical.original k (1+4*t)) U := by
    intro t ht
    exact ((FirstWeight.continuous (by linarith [ht.1] : 1 < 1+4*t) k).comp
      (f := fun x : ℝ => 1+4*x) (by fun_prop)).continuousWithinAt
  have hm : AEStronglyMeasurable (fun t : ℝ => Physical.original k (1-t)) (volume.restrict U) := by
    apply ((measurable_gap hk).add (hc.aestronglyMeasurable measurableSet_Ioo)).congr
    filter_upwards with t
    simp [gap]
  apply (hg.add ho).mono' ((measurable_id.pow_const _).aestronglyMeasurable.mul
    (hm.sub aestronglyMeasurable_const).norm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Pi.mul_apply,id_eq,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)),Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.rpow_nonneg ht.1.le _)

theorem interior (hk : -1 < k.re) (ha : 0 < α) (ha' : α < 1)
    (ha'' : α < 2*(k.re + 1)) :
    (fun h : ℝ => ∫ t in Ioo 0 h, ‖Physical.original k (1-t) - Physical.original k 1‖)
      =o[𝓝[>] 0] fun h => h^(1+α) :=
  WallMean.mean ha (by norm_num : (0:ℝ)<1/16) (weighted hk ha ha' ha'')

end Cue.WallAverage
