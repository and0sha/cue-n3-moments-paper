import Cue.InversionJets
import Cue.InversionWeight

/-! # Analyticity on moving inverse tests

Pair the exact second-order Taylor remainder with the chart. A uniform
jet estimate on its fixed support bounds that pairing as the parameter
moves. This proves differentiability without assuming an analytic map
into test space. -/
noncomputable section
namespace Cue.InversionAnalytic
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionAxis InversionTest InversionWeight
open scoped Topology ContDiff Distributions

variable {H : Family axis} {a z : ℂ} {r : ℝ} {w : Weight}

def transform (c e : ℂ) (H : Family axis) : Family axis := fun φ z => H (T c e z φ) z

theorem bound (h : Disk H a r) (hw : Smooth w) :
    Uniform (fun φ z => H (InversionTest.apply hw z φ) z) (closedBall a r) := by
  intro K hK
  let L : Compacts ℝ := ⟨invSet K,compact K.isCompact hK⟩
  obtain ⟨N,C,hC,hb⟩ := h.bound L (positive hK)
  obtain ⟨E,hE,he⟩ := InversionJets.uniform K.isCompact hK (isCompact_closedBall a r) N hw
  refine ⟨N,C*E,mul_nonneg hC hE,fun φ hs B hB hj z hz => ?_⟩
  rw [mul_assoc]
  exact hb _ (mapped hw z φ hs) _ (mul_nonneg hE hB) (he z hz φ hs _ hB hj) z hz

theorem fixed (h : Disk H a r) (hw : Smooth w) (φ : Test) :
    ∃ C : ℝ, ∀ z ∈ closedBall a r, ‖H (InversionTest.apply hw z φ) z‖ ≤ C := by
  let K : Compacts ℝ := ⟨tsupport φ,φ.hasCompactSupport⟩
  obtain ⟨N,C,_,hb⟩ := bound h hw K φ.tsupport_subset
  let f : 𝓓_{K}(ℝ, ℂ) := ⟨φ,φ.contDiff,fun _ hs => image_eq_zero_of_notMem_tsupport hs⟩
  exact ⟨_,hb φ (Subset.refl _) _ (nonneg f N) (jet f N)⟩

theorem diff (h : Disk H a r) (hz : z ∈ ball a r) (c e : ℂ) (φ : Test) :
    DifferentiableAt ℂ (transform c e H φ) z := by
  let A := T c e z φ
  let B := InversionTest.apply (first_smooth c e) z φ
  let R (t : ℂ) := InversionTest.apply (remainder_smooth c e z) t φ
  have hh : ∀ᶠ t in 𝓝[≠] z, t ∈ closedBall a r :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hu : Tendsto (fun t => (t-z)*H (R t) t) (𝓝[≠] z) (𝓝 0) := by
    obtain ⟨C,hC⟩ := fixed h (remainder_smooth c e z) φ
    have ht : Tendsto (fun t => t-z) (𝓝[≠] z) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] z) (𝓝 z)).sub_const z)
    exact ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (hh.mono (fun t ht => hC t ht)))
  have ha := hasDerivAt_iff_tendsto_slope.mp
    (h.hol A z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  have hb := (h.hol B z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt
    (s := {z}ᶜ) |>.tendsto
  refine (hasDerivAt_iff_tendsto_slope.mpr (((ha.add hb).add hu).congr' ?_)).differentiableAt
  filter_upwards [hh,self_mem_nhdsWithin] with t ht hn
  have he : T c e t φ = A + (t-z) • B + (t-z)^2 • R t := expansion _ _ _ _ _
  have hne : t-z ≠ 0 := sub_ne_zero.mpr hn
  rw [slope_def_field,slope_def_field,transform,he,h.add _ _ t ht,h.add _ _ t ht,
    h.scale _ _ t ht,h.scale _ _ t ht]
  change _ = (_ - H A z) / (t-z)
  field_simp
  ring

theorem disk (h : Disk H a r) (c e : ℂ) :
    Disk (transform c e H) a (r/2) := by
  have hp := h.pos
  have hi : closedBall a (r/2) ⊆ ball a r := closedBall_subset_ball (by linarith)
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · intro φ z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isOpen_ball.mem_nhds (hi hz)] with w hw using diff h hw c e φ
  · intro φ ψ z hz
    unfold transform
    rw [map_add,h.add _ _ _ (ball_subset_closedBall (hi hz))]
  · intro d φ z hz
    unfold transform
    rw [map_smul,h.scale _ _ _ (ball_subset_closedBall (hi hz))]
  · intro K hK
    obtain ⟨N,C,hC,hu⟩ := bound h (InversionWeight.smooth c e) K hK
    exact ⟨N,C,hC,fun φ hs B hB hj z hz => hu φ hs B hB hj z (ball_subset_closedBall (hi hz))⟩

end Cue.InversionAnalytic
