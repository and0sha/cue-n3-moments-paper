import Cue.CrossBasic
import Mathlib.Analysis.Complex.AbsMax

/-! # Control at a crossing by a fixed enclosing Mellin circle

The quotient may have a spurious denominator zero at the centre.
The analytic extension is bounded by the original boundary values. -/
noncomputable section
namespace Cue.CrossCircle
open Filter Metric Complex PrincipalPart EdgeFactors EdgeData
open scoped Topology

variable {F : ℂ → ℂ} {p w k : ℂ} {R B : ℝ}

theorem maximum (hr : 0 < R) (hf : Regular p F)
    (ha : ∀ z ∈ closedBall p R, z ≠ p → AnalyticAt ℂ F z)
    (hb : ∀ z ∈ sphere p R, ‖F z‖ ≤ B)
    (hw : w ∈ closedBall p R) (hn : w ≠ p) : ‖F w‖ ≤ B := by
  obtain ⟨g,hg,he⟩ := hf
  let H := Function.update F p (g p)
  have he' (z : ℂ) (hz : z ≠ p) : H z = F z := Function.update_of_ne hz _ _
  have hh : AnalyticOnNhd ℂ H (closedBall p R) := by
    intro z hz
    by_cases h : z = p
    · subst z
      apply hg.congr
      filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
      by_cases hx' : x = p
      · simp [H,hx']
      exact (hx hx').symm.trans (he' x hx').symm
    exact (ha z hz h).congr ((eventually_ne_nhds h).mono fun x hx => (he' x hx).symm)
  rw [← closure_ball _ hr.ne'] at hh hw
  rw [← he' w hn]
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hh.differentiableOn.diffContOnCl _ hw
  intro z hz
  have hs := frontier_ball_subset_sphere hz
  have hn : z ≠ p := dist_pos.mp (show 0 < dist z p by rwa [mem_sphere.mp hs])
  rw [he' z hn]
  exact hb _ hs

theorem continuous_tail (f : Face) (n : ℕ) :
    Continuous (fun u : ℂ × ℂ => tailProd f n u.1 u.2) := by
  have hc : Continuous (fun u : ℂ × ℂ => CommonDen.denom (ind u.1) n u.2) := by
    unfold CommonDen.denom
    induction n with
    | zero => simp; exact continuous_const
    | succ n ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (by unfold ind c; fun_prop)
  apply Continuous.mul _ hc
  cases f <;> simp only [rest,left,right,c,Cone.w₂,Cone.w₃,Cone.w₄] <;> fun_prop

theorem inverse (f : Face) (n : ℕ) (hn : ∀ w ∈ sphere p R, tailProd f n k w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 k, ∀ w ∈ sphere p R, ‖(tailProd f n z w)⁻¹‖ ≤ B := by
  have hc : ContinuousOn (fun w => (tailProd f n k w)⁻¹) (sphere p R) :=
    (diff_w f n k).continuous.continuousOn.inv₀ hn
  obtain ⟨C,hC⟩ := (isCompact_sphere p R).exists_bound_of_continuousOn hc
  refine ⟨C+1,(isCompact_sphere p R).eventually_forall_of_forall_eventually ?_⟩
  intro w hw
  exact (((continuous_tail f n).continuousAt (x := (k,w))).inv₀ (hn w hw)).norm.eventually
    (ge_mem_nhds (lt_of_le_of_lt (hC _ hw) (lt_add_one _)))

end Cue.CrossCircle
