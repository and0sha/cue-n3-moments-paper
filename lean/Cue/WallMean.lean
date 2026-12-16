import Cue.MellinWall

/-! # From a weighted Mellin bound to a mean asymptotic at the wall -/
noncomputable section
namespace Cue.WallMean

open Filter Set MeasureTheory Asymptotics
open scoped Topology

variable {g : ℝ → ℂ} {α δ : ℝ}

theorem tail {f : ℝ → ℝ} (hd : 0 < δ) (hf : IntegrableOn f (Ioo 0 δ)) :
    Tendsto (fun h => ∫ t in Ioo 0 h, f t) (𝓝[>] 0) (𝓝 0) := by
  let F (h : ℝ) := (Ioo 0 h).indicator f
  have hi : Integrable (F δ) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), h < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)
  have ht : Tendsto (fun h => ∫ t, F h t) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖F δ t‖)
      ?_ ?_ hi.norm ?_
    · filter_upwards [he] with h hh
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hf.mono_set (Ioo_subset_Ioo_right hh.le))).aestronglyMeasurable
    · filter_upwards [he] with h hh
      apply Eventually.of_forall
      intro t
      by_cases ht : t ∈ Ioo 0 h
      · simp [F,ht,Ioo_subset_Ioo_right hh.le ht]
      simp [F,ht]
    apply Eventually.of_forall
    intro t
    apply tendsto_const_nhds.congr'
    by_cases hp : 0 < t
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with h hh
      exact (indicator_of_notMem (show t ∉ Ioo 0 h from fun ht => lt_asymm hh ht.2) f).symm
    exact Eventually.of_forall fun h =>
      (indicator_of_notMem (show t ∉ Ioo 0 h from fun ht => hp ht.1) f).symm
  simpa only [F,integral_indicator measurableSet_Ioo,integral_zero] using ht

theorem cancel {t : ℝ} (ht : 0 < t) (α : ℝ) (g : ℝ → ℂ) :
    (t^(-1-α) * ‖g t‖) * t^(1+α) = ‖g t‖ := by
  rw [mul_right_comm,← Real.rpow_add ht,show -1-α+(1+α)=0 by ring,Real.rpow_zero,one_mul]

theorem norm_integrable (ha : 0 < α)
    (hg : IntegrableOn (fun t : ℝ => t^(-1-α) * ‖g t‖) (Ioo 0 δ)) :
    IntegrableOn (fun t => ‖g t‖) (Ioo 0 δ) := by
  have hc : Continuous (fun t : ℝ => t^(1+α)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  apply (hg.mul_continuousOn_of_subset hc.continuousOn measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
  exact fun _ ht => cancel ht.1 α g

theorem integrable (ha : 0 < α)
    (hg : IntegrableOn (fun t : ℝ => t^(-1-α) * ‖g t‖) (Ioo 0 δ))
    (hm : AEStronglyMeasurable g (volume.restrict (Ioo 0 δ))) :
    IntegrableOn g (Ioo 0 δ) :=
  (norm_integrable ha hg).mono' hm (Eventually.of_forall fun _ => le_rfl)

theorem mean (ha : 0 < α) (hd : 0 < δ)
    (hg : IntegrableOn (fun t : ℝ => t^(-1-α) * ‖g t‖) (Ioo 0 δ)) :
    (fun h : ℝ => ∫ t in Ioo 0 h, ‖g t‖) =o[𝓝[>] 0] fun h => h^(1+α) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd),
    (tail hd hg).eventually (gt_mem_nhds hc)] with h hh hh' he
  have hp : 0 < h := hh
  have hs : Ioo (0:ℝ) h ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (le_of_lt hh')
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_lt he)
    (Real.rpow_nonneg hp.le (1+α)))
  rw [← integral_mul_const]
  apply integral_mono_ae ((norm_integrable ha hg).mono_set hs) ((hg.mono_set hs).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (cancel ht.1 α g).symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (by positivity))
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)))

end Cue.WallMean
