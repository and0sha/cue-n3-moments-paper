import Cue.LimitFill
import Cue.StepRate
import Cue.CrossPair

/-! # Transport of the exterior pair coefficient from -1 to 0 -/
noncomputable section
namespace Cue.LimitDouble
open Filter Asymptotics EdgeResidue StepRate ResidueParameter Complex
open scoped Topology

def Recurs (i : Bool) (f : EdgeFactors.Face) :=
  ∀ k ∈ domain, 0 < k.re →
    den f k * amplitude i f (k-1) = num i f k * amplitude i f k

theorem factor (hr : Recurs false .pair) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      amplitude false .pair =ᶠ[𝓝 0] (fun z => z^2 * H z) := by
  obtain ⟨g,hg,he⟩ := LimitPole.extends_left
  have ht : Tendsto (fun z : ℂ => z-1) (𝓝 0) (𝓝 (-1)) :=
    by simpa using (continuous_id.sub (continuous_const (y := (1:ℂ)))).tendsto (0:ℂ)
  have hp : AnalyticAt ℂ (fun z => g (z-1)) 0 :=
    (show AnalyticAt ℂ g (0-1) by simpa).comp (f := fun z => z-1)
      (analyticAt_id.sub analyticAt_const)
  let Q := num false .pair
  have hn : Q 0 ≠ 0 := by norm_num [Q,num]
  have hd : Differentiable ℂ Q := by unfold Q num;fun_prop
  let H := fun z => 32*(2*z+3)*g (z-1)/Q z
  have ha : AnalyticAt ℂ H 0 :=
    (((show Differentiable ℂ (fun z : ℂ => 32*(2*z+3)) by fun_prop).analyticAt _).mul hp).div
      (hd.analyticAt _) hn
  refine ⟨H,ha,LimitFill.agree (by simpa using CrossPair.analytic_nat false 0)
    ((analyticAt_id.pow 2).mul ha) ?_⟩
  filter_upwards [ht.eventually he,hd.continuous.continuousAt.eventually_ne hn] with z h hz hl hi
  have h₁ : z ∈ domain := ⟨by linarith,off_axis hi⟩
  have h₂ : z-1 ∈ domain := ⟨by simp; linarith,off_axis (by simpa using hi)⟩
  have hx : 32*z^2*(2*z+3) * g (z-1) = Q z * amplitude false .pair z := by
    rw [← h h₂]
    exact hr z h₁ hl
  unfold H
  rw [← mul_div_assoc,eq_div_iff hz,mul_comm _ (Q z),← hx]
  ring

theorem bound (hr : Recurs false .pair) :
    amplitude false .pair =O[𝓝[≠] (0:ℂ)] (fun z : ℂ => z^2) := by
  obtain ⟨g,hg,he⟩ := factor hr
  apply IsBigO.of_bound (‖g 0‖+1)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [he,hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz hb
  rw [hz,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _)

end Cue.LimitDouble
