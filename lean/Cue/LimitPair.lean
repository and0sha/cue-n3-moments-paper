import Cue.LimitPeriodic

/-! # Uniqueness of the pair connection factor given the lowering recurrence -/
noncomputable section
namespace Cue.LimitPair
open Filter Set Complex EdgeFactors EdgeResidue ResidueParameter PrincipalRatios
open PrincipalPart LimitGrowth LimitFill LimitDouble StepRate LimitPeriodic
open scoped Topology Real

variable {k : ℂ}

theorem clears : Clears .pair := fun _ hk => CrossPair.regular hk

theorem bounded : PolyBound (fill (error .pair)) := by
  have h₁ := LimitGrowth.bound true .pair
  have h₂ := LimitGrowth.bound false .pair
  obtain ⟨C,N,hC,hh⟩ := h₁.sub (cotangent.mul h₂)
  refine ⟨C,N,hC,fun z hl hu hi => ?_⟩
  have hz : z ∈ domain := ⟨by linarith,off_axis (by intro h; norm_num [h] at hi)⟩
  rw [equal (analytic_error hz _)]
  exact hh z hl hu hi

theorem initial (hr : Recurs false .pair) : fill (error .pair) 0 = 0 := by
  obtain ⟨g,hg,he,h⟩ := CrossPair.defect_zero (LimitDouble.bound hr)
  exact (value hg h).trans he

theorem pair (hr : ∀ i, Recurs i .pair) (hk : k ∈ domain) :
    amplitude true .pair k = -cot (π*k) * amplitude false .pair k := by
  obtain ⟨G,ha,hG,hp⟩ := normalize hr clears
  let F := fun z => G z * fill (error .pair) z
  have h : AnalyticOnNhd ℂ F pos := fun z hz => by
    have hl : -1 < z.re := lt_trans (by norm_num) hz
    exact (ha _ hl).1.mul (analytic (clears _ hl))
  exact vanish clears (initial (hr false)) ha
    (VerticalLiouville.constant F h hp (hG.mul bounded)) hk

end Cue.LimitPair
