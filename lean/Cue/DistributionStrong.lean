import Cue.DistributionTaylor

/-! # Convergence of the Taylor series in the topology of distributions

The bound on the whole disk is continuous in the test argument.
Cauchy estimates therefore give a common summable majorant on any
compact subset of test space, with no common support assumption. -/
noncomputable section
namespace Cue.DistributionStrong
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionTaylor Complex
open scoped Topology ContDiff Distributions CompactConvergenceCLM

variable {Ω : Opens ℝ} {H : Family Ω} {a z : ℂ} {r : ℝ}

theorem separates (L : Dual Ω) (φ : Tests Ω) (hn : L φ ≠ 0) :
    realTests L ≠ 0 := by
  intro h
  have hz (ψ : 𝓓(Ω, ℝ)) : L (complexify ψ) = 0 := by rw [← eval,h];rfl
  let f := TestFunction.postcompCLM reCLM φ
  let g := TestFunction.postcompCLM imCLM φ
  have he : φ = complexify f + I • complexify g := by
    ext t
    change φ t = ((φ t).re:ℂ) + I*((φ t).im:ℂ)
    rw [mul_comm I,Complex.re_add_im]
  apply hn
  rw [he,map_add,map_smul,hz,hz,smul_zero,add_zero]

theorem strong (h : Disk H a r) (hz : z ∈ ball a r) :
    HasSum (fun n : ℕ => (z-a)^n • realTests (coefficient h n))
      (realTests (h.atPoint (ball_subset_closedBall hz))) := by
  change Tendsto (fun t : Finset ℕ => ∑ n ∈ t, (z-a)^n • realTests (coefficient h n))
    atTop (𝓝 (realTests (h.atPoint (ball_subset_closedBall hz))))
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn _ _ _).mpr
  intro K hK
  change IsCompact K at hK
  have hc : Continuous (fun φ : 𝓓(Ω, ℝ) => h.values (complexify φ)) :=
    h.values.continuous.comp complexify.continuous
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hr := h.pos
  have ht : ‖z-a‖/r < 1 := (div_lt_one hr).mpr (by rwa [← dist_eq_norm])
  have hs := (summable_geometric_of_lt_one (by positivity) ht).mul_left C
  let f (n : ℕ) (φ : 𝓓(Ω, ℝ)) := (z-a)^n * coefficient h n (complexify φ)
  have hu := tendstoUniformlyOn_tsum (f := f) (s := K) hs fun n φ hφ =>
    majorant h (complexify φ) C (hC φ hφ) n z
  refine (hu.congr_right (g := fun φ => H (complexify φ) z)
    (fun φ _ => (scalar h hz (complexify φ)).tsum_eq)).congr ?_
  filter_upwards with t φ _
  simp only [f,UniformConvergenceCLM.sum_apply,UniformConvergenceCLM.smul_apply,smul_eq_mul]
  rfl

/-- A power series converging in Mathlib's compact-convergence topology. -/
def Expansion (H : Family Ω) (a : ℂ) (r : ℝ) :=
  ∃ (Y : ℂ → 𝓓'(Ω, ℂ)) (A : ℕ → 𝓓'(Ω, ℂ)),
    ∀ z ∈ ball a r, (∀ φ, Y z φ = H (complexify φ) z) ∧
      HasSum (fun n => (z-a)^n • A n) (Y z)

theorem expansion (h : Disk H a r) : Expansion H a r := by
  classical
  let Y : ℂ → 𝓓'(Ω, ℂ) := fun z =>
    if hz : z ∈ closedBall a r then realTests (h.atPoint hz) else 0
  refine ⟨Y,fun n => realTests (coefficient h n),fun z hz => ?_⟩
  simp only [Y,dif_pos (ball_subset_closedBall hz)]
  exact ⟨fun _ => rfl,strong h hz⟩

end Cue.DistributionStrong
