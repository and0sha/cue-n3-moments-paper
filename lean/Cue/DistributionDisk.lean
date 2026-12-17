import Cue.DistributionTests
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Holomorphic distribution charts on a common parameter disk -/
noncomputable section
namespace Cue.DistributionDisk
open TopologicalSpace Filter Set Metric DistributionTests
open scoped Topology ContDiff Distributions

abbrev Family (Ω : Opens ℝ) := Tests Ω → ℂ → ℂ

variable {Ω : Opens ℝ}

def Uniform (H : Family Ω) (s : Set ℂ) :=
  ∀ (K : Compacts ℝ), (K : Set ℝ) ⊆ Ω → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ φ : Tests Ω, tsupport φ ⊆ K → ∀ M, 0 ≤ M → JetBound φ N M →
      ∀ z ∈ s, ‖H φ z‖ ≤ C*M

structure Disk (H : Family Ω) (a : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  hol : ∀ φ, AnalyticOnNhd ℂ (H φ) (closedBall a r)
  add : ∀ φ ψ, ∀ z ∈ closedBall a r, H (φ+ψ) z = H φ z + H ψ z
  scale : ∀ c : ℂ, ∀ φ, ∀ z ∈ closedBall a r, H (c • φ) z = c * H φ z
  bound : Uniform H (closedBall a r)

variable {H : Family Ω} {a z : ℂ} {r : ℝ}

theorem Disk.center (h : Disk H a r) : a ∈ closedBall a r := mem_closedBall_self h.pos.le

theorem Disk.diff (h : Disk H a r) (φ : Tests Ω) :
    DifferentiableOn ℂ (H φ) (closedBall a r) :=
  fun w hw => (h.hol φ w hw).differentiableAt.differentiableWithinAt

def Disk.linear (h : Disk H a r) (hz : z ∈ closedBall a r) : Tests Ω →ₗ[ℂ] ℂ where
  toFun φ := H φ z
  map_add' φ ψ := h.add φ ψ z hz
  map_smul' c φ := h.scale c φ z hz

def Disk.atPoint (h : Disk H a r) (hz : z ∈ closedBall a r) : Dual Ω :=
  lift (h.linear hz) (by
    intro K hK
    obtain ⟨n,C,hC,hu⟩ := h.bound K hK
    exact ⟨n,C,hC,fun φ hp M hM hm => hu φ hp M hM hm z hz⟩)

def Disk.map (h : Disk H a r) : Tests Ω →ₗ[ℂ] C(↥(closedBall a r),ℂ) where
  toFun φ := ⟨fun w => H φ w, (h.hol φ).continuousOn.restrict⟩
  map_add' φ ψ := ContinuousMap.ext fun w => h.add φ ψ _ w.property
  map_smul' c φ := ContinuousMap.ext fun w => h.scale c φ _ w.property

def Disk.values (h : Disk H a r) : Tests Ω →L[ℂ] C(↥(closedBall a r),ℂ) :=
  lift h.map (by
    intro K hK
    obtain ⟨n,C,hC,hu⟩ := h.bound K hK
    refine ⟨n,C,hC,fun φ hp M hM hm => ?_⟩
    haveI : Nonempty ↥(closedBall a r) := ⟨⟨a,h.center⟩⟩
    exact (ContinuousMap.norm_le_of_nonempty _).mpr (fun w => hu φ hp M hM hm _ w.property))

theorem Disk.closure (h : Disk H a r) (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (closedBall a r)) (C : ℝ)
    (hc : ∀ w ∈ sphere a r, ‖g w‖ ≤ C) (hz : z ∈ closedBall a r) : ‖g z‖ ≤ C := by
  have hd : DifferentiableOn ℂ g (closedBall a r) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (Subset.refl _)) (by rwa [frontier_ball _ h.pos.ne'])
    (by rwa [closure_ball _ h.pos.ne'])

theorem Disk.multiply (h : Disk H a r) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall a r)) :
    Disk (fun φ z => g z * H φ z) a r := by
  refine ⟨h.pos,fun φ z hz => (hg z hz).mul (h.hol φ z hz),
    fun φ ψ z hz => by rw [h.add φ ψ _ hz,mul_add],
    fun c φ z hz => by rw [h.scale c φ _ hz,mul_left_comm],?_⟩
  intro K hK
  obtain ⟨n,C,hC,hu⟩ := h.bound K hK
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg.continuousOn
  have hl := (norm_nonneg _).trans (hL a h.center)
  refine ⟨n,L*C,mul_nonneg hl hC,fun φ hp M hM hm z hz => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (hL _ hz) (hu _ hp M hM hm _ hz) (norm_nonneg _) hl

end Cue.DistributionDisk
