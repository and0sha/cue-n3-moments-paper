import Cue.LastDisk
import Cue.CrossHalf
import Cue.VerticalTransport

/-! # A secondary pole with zero residue in the interpolated difference -/
noncomputable section
namespace Cue.LastCross
open Filter Metric PrincipalPart EdgeFactors EdgeResidue SeriesMatch Cone
open CrossCircle CrossCompare CrossBasic ResidueParameter EdgeMellin LimitFill Endpoint
open scoped Topology

variable {k p z u r : ℂ} {j : ℕ} {E : ℂ → ℂ} {R : ℝ}
open LastRows LastDisk LimitPeriodic
open scoped Real

theorem close {u : ℂ → ℂ} (h : Continuous u) (he : u k = p) (hr : 0 < R) :
    ∀ᶠ z in 𝓝 k, dist (u z) p < R :=
  ((h.dist continuous_const).continuousAt (x := k)).eventually
    (gt_mem_nhds (by simpa [he]))

theorem remove {v : ℂ → ℂ} (hk : -1 < k.re) (hp : w₄ k = -↑j)
    (hv : Continuous v) (hv' : v k = -↑j) (h : One k v)
    (hE : AnalyticAt ℂ E (-↑j)) (he : E (-↑j) = (-1)^j)
    (hc : ∀ z ∈ domain, z ≠ k → AnalyticAt ℂ E (v z) →
      Regular (v z) (fun w => transform true z w - E w * transform false z w))
    (hn : ∀ z, z ≠ k → v z ≠ -↑j ∧ w₄ z ≠ v z) :
    Regular k (CrossMoving.defect .triple E) := by
  have ha : AnalyticAt ℂ E (root .triple k) := by rw [root,hp];exact hE
  apply removable ((EdgeResonance.meromorphic true .triple k hk).sub
    ((ha.comp ((diff_root .triple).analyticAt k)).meromorphicAt.mul
      (EdgeResonance.meromorphic false .triple k hk)))
  obtain ⟨r₀,hr₀,hs₀,hd⟩ := around hk h hp
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hE.eventually_analyticAt
  let R := min r r₀
  have hR : 0 < R := by unfold R;positivity
  have hs : R ≤ 1/2 := (min_le_right _ _).trans hs₀
  have hA : AnalyticOnNhd ℂ E (closedBall (-(j:ℂ)) R) :=
    fun _ hw => hr' (closedBall_subset_closedBall (min_le_left _ _) hw)
  obtain ⟨B,hB⟩ := bound (f := .triple) hk hA hR hs
    (fun w hw hw' => hd.self_of_nhds w (closedBall_subset_closedBall (min_le_right _ _) hw)
      hw' (hv'.symm ▸ hw'))
  refine ⟨B,?_⟩
  have ht := close (show Continuous w₄ from (diff_root .triple).continuous) hp hR
  filter_upwards [nearby hk,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hd.and (hB.and (ht.and (close hv hv' hR))))]
    with z hz hz' hx
  obtain ⟨hd',hb,hw,hu⟩ := hx
  obtain ⟨h₁,h₂⟩ := hn z hz'
  have h₃ (w : ℂ) (h : w ∈ closedBall (-(j:ℂ)) R) :=
    hd' w (closedBall_subset_closedBall (min_le_right _ _) h)
  have h₄ := hc z hz hz' (hA _ (mem_closedBall.mpr hu.le))
  have hm : Regular (v z) (fun w => transform true z w - E w * transform false z w - 0/(w-v z)) :=
    by simpa using h₄
  change ‖CrossMoving.defect .triple E z‖ ≤ B
  rw [← at_root (r := 0) hz h₂ (hA _ (mem_closedBall.mpr hw.le))
    (half (closedBall_subset_closedBall hs (mem_closedBall.mpr hw.le)))]
  apply LastDisk.maximum hR (disk hz hR hs hu h₁ hA he h₃ hm) _ (mem_closedBall.mpr hw.le)
  intro w hw
  have hdw := mem_sphere.mp hw
  have hvw : w ≠ v z := by intro e;rw [e] at hdw;exact hu.ne hdw
  have hd'' := h₃ w (sphere_subset_closedBall hw) (dist_pos.mp (hdw.symm ▸ hR)) hvw
  rw [equal (LastDisk.off hz hvw (hA _ (sphere_subset_closedBall hw))
    (half (closedBall_subset_closedBall hs (sphere_subset_closedBall hw))) hd'')]
  simpa [adjusted] using hb w hw

end Cue.LastCross
