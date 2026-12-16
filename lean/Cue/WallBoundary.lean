import Cue.WallTrace
import Cue.WallAbel
import Cue.FirstAbel

/-! # The trace of the Weyl integral and the common ordinary residue -/
noncomputable section
namespace Cue.WallBoundary
open WallSmooth WeylAE MeasureTheory Set Filter Complex ResiduePhysical WeylCutoff Torus
open ZeroLocus hiding B D weight
open scoped Topology

variable {k : ℂ}

theorem integrable (hk : -1 < k.re) : IntegrableOn (weight k 1) cube :=
  WallTrace.integrable WallAbel.bound hk

theorem analytic (hk : -1 < k.re) :
    AnalyticAt ℂ (fun z => Physical.original z 1) k :=
  WallTrace.analytic WallAbel.bound hk

theorem exterior (hk : -1 < k.re) :
    Tendsto (Physical.original k) (𝓝[>] 1) (𝓝 (Physical.original k 1)) :=
  WallTrace.limit WallAbel.bound hk

theorem continuous (hk : 0 < k.re) : Continuous (Physical.original k) := by
  have hj : Continuous (fun p : Point => weight k p.1 p.2) := by
    apply Continuous.mul _ (smooth_D.continuous.comp continuous_snd)
    exact continuous_iff_continuousAt.mpr fun p =>
      (Complex.continuousAt_ofReal_cpow_const _ _ (.inl hk)).comp
        (f := fun p : Point => B p.1 p.2) WallTrace.continuous_B.continuousAt
  exact continuous_const.mul (continuous_integral cube_compact hj)

theorem positive (i : Bool) (hk : 0 < k.re) : WallZero.constant i k = Physical.original k 1 := by
  have hc : Continuous (physical i χ k) :=
    smooth.continuous.mul ((continuous hk).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have hs (t : ℝ) (ht : 1 ≤ t) : physical i χ k t = 0 := by
    simp [physical,Strip.physical,away (by linarith : 1/2 ≤ t)]
  have hl : Tendsto (physical i χ k) (𝓝[>] 0) (𝓝 (Physical.original k 1)) := by
    have he : χ 0 = 1 := near.eq_of_nhds
    simpa [physical,Strip.physical,he] using ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  exact tendsto_nhds_unique (WallZero.limit i (by linarith : -1 < k.re))
    (FirstAbel.mellin_limit hc.continuousOn hs hl)

theorem value (i : Bool) (hk : -1 < k.re) : WallZero.constant i k = Physical.original k 1 := by
  have ha : AnalyticOnNhd ℂ (WallZero.constant i) (ResidueWindow.region (-1)) :=
    fun _ => WallZero.analytic i
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ => analytic) (ResidueWindow.connected_region _)
    (show (1:ℂ) ∈ ResidueWindow.region (-1) by norm_num [ResidueWindow.region])
    (Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)) fun _ h => positive i h) hk

theorem residue (i : Bool) (hk : -1 < k.re) :
    Endpoint.HasResidue (EdgeMellin.transform i k) 0 (Physical.original k 1) :=
  value i hk ▸ WallZero.residue i hk

theorem abel (i : Bool) (hk : -1 < k.re) :
    Tendsto (fun y : ℝ => (y:ℂ)*mellin (physical i χ k) y) (𝓝[>] 0)
      (𝓝 (Physical.original k 1)) :=
  value i hk ▸ WallZero.limit i hk

end Cue.WallBoundary
