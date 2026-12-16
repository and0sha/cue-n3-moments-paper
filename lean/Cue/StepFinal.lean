import Cue.StepProjection
import Cue.PrincipalRatios

/-! Scalar shift for the actual leading Mellin residues. -/
noncomputable section
namespace Cue.StepFinal
open StepRate EdgeFactors ResidueParameter EdgeResidue Filter Complex
open scoped Topology

variable {k : ℂ}

theorem plus (hk : k ∈ domain) : k+1 ∈ domain := by
  refine ⟨by simp;linarith [hk.1],fun n hn => hk.2.1 (n-4) ?_,fun n hn => hk.2.2 (n-3) ?_⟩
  all_goals push_cast; linear_combination hn

theorem minus (hk : k ∈ domain) (hp : 0 < k.re) : k-1 ∈ domain := by
  refine ⟨by simp;linarith,fun n hn => hk.2.1 (n+4) ?_,fun n hn => hk.2.2 (n+3) ?_⟩
  all_goals push_cast; linear_combination hn

theorem upward (i : Bool) (f : Face) (hk : k ∈ domain) :
    den f (k+1) * amplitude i f k = num i f (k+1) * amplitude i f (k+1) := by
  have hd : Differentiable ℂ (fun z => den f (z+1)) := by cases f <;> simp only [den] <;> fun_prop
  have hn : Differentiable ℂ (fun z => num i f (z+1)) := by cases f <;> simp only [num] <;> fun_prop
  have hl : AnalyticOnNhd ℂ (fun z => den f (z+1) * amplitude i f z) domain :=
    fun z hz => (hd.analyticAt z).mul (varies i f z hz)
  have hr : AnalyticOnNhd ℂ (fun z => num i f (z+1) * amplitude i f (z+1)) domain :=
    fun z hz => (hn.analyticAt z).mul ((varies i f _ (plus hz)).comp
      (f := fun z => z+1) (analyticAt_id.add analyticAt_const))
  have ho : 5+I ∈ domain := ⟨by norm_num,off_axis (by norm_num)⟩
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr connected ho ?_ hk
  filter_upwards [PrincipalRatios.opened ho, (isOpen_lt continuous_const continuous_re).mem_nhds
    (show 4 < (5+I).re by norm_num)] with z hz hp
  simpa using StepProjection.classical_shift (plus hz) (by simpa using hz)
    (by simp;linarith) i f

theorem recurrence (i : Bool) (f : Face) (hk : k ∈ domain) (hp : 0 < k.re) :
    den f k * amplitude i f (k-1) = num i f k * amplitude i f k := by
  simpa using upward i f (minus hk hp)

end Cue.StepFinal
