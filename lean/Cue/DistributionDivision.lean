import Cue.DistributionDisk

/-! # Cancelling a common zero without losing a uniform disk

The maximum principle for the divided difference preserves the test
seminorm estimate. Its order is unchanged. -/
noncomputable section
namespace Cue.DistributionDivision
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
open scoped Topology ContDiff Distributions

variable {Ω : Opens ℝ} {H : Family Ω} {a z : ℂ} {r : ℝ}

def lower (H : Family Ω) (a : ℂ) : Family Ω := fun φ => dslope (H φ) a

theorem scaled (hz : ∀ φ, H φ a = 0) (φ : Tests Ω) (z : ℂ) :
    (z-a)*lower H a φ z = H φ z := by
  simpa only [smul_eq_mul,hz φ,sub_zero] using sub_smul_dslope (H φ) a z

theorem analytic (h : Disk H a r) (φ : Tests Ω) :
    AnalyticOnNhd ℂ (lower H a φ) (closedBall a r) := by
  intro w hw
  by_cases he : w = a
  · subst w
    obtain ⟨_,hp⟩ := h.hol φ a h.center
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have ha := ((h.hol φ w hw).sub (analyticAt_const (v := H φ a))).div
    (analyticAt_id.sub (analyticAt_const (v := a))) (sub_ne_zero.mpr he)
  refine ha.congr ?_
  filter_upwards [eventually_ne_nhds he] with t ht
  simp only [lower,dslope_of_ne _ ht,slope_def_field,Pi.div_apply,Pi.sub_apply,id_eq]

theorem cancel {f g : ℂ → ℂ} (ha : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ g a)
    (hr : 0 < r) (he : ∀ z ∈ closedBall a r, (z-a)*f z = (z-a)*g z)
    (z : ℂ) (hz : z ∈ closedBall a r) : f z = g z := by
  have hh (w : ℂ) (hw : w ∈ closedBall a r) (hn : w ≠ a) : f w = g w :=
    mul_left_cancel₀ (sub_ne_zero.mpr hn) (he w hw)
  by_cases hn : z = a
  · subst z
    apply (ha.frequently_eq_iff_eventually_eq hb).mp _ |>.self_of_nhds
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a hr),
      self_mem_nhdsWithin] with w hw hw' using hh w hw hw'
  exact hh _ hz hn

theorem divide (h : Disk H a r) (hz : ∀ φ, H φ a = 0) :
    Disk (lower H a) a r := by
  have ha (φ) := analytic h φ a h.center
  refine ⟨h.pos,analytic h,?_,?_,?_⟩
  · intro φ ψ
    apply cancel (ha _) ((ha φ).add (ha ψ)) h.pos
    intro z hZ
    simp only [Pi.add_apply,mul_add,scaled hz,h.add _ _ z hZ]
  · intro c φ
    apply cancel (ha _) ((analyticAt_const (v := c)).mul (ha φ)) h.pos
    intro z hZ
    simp only [Pi.mul_apply]
    rw [mul_left_comm (z-a) c,scaled hz,scaled hz,h.scale c φ z hZ]
  · intro K hK
    obtain ⟨n,C,hC,hu⟩ := h.bound K hK
    have hr := h.pos
    refine ⟨n,C/r,div_nonneg hC hr.le,fun φ hp M hM hm z hZ => ?_⟩
    refine h.closure _ (analytic h φ) _ (fun w hw => ?_) hZ
    have hle := hu φ hp M hM hm w (sphere_subset_closedBall hw)
    rw [← scaled hz φ w,norm_mul,← dist_eq_norm,mem_sphere.mp hw] at hle
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
    exact hle

end Cue.DistributionDivision
