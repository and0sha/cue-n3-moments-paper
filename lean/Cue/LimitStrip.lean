import Cue.LimitOther
import Cue.LimitPair
import Cue.LastQuarter
import Cue.CrossRadial
import Cue.StepFourth
import Cue.StepFinal

/-! # Removal in one fundamental strip suffices for the physical recurrence -/
noncomputable section
namespace Cue.LimitStrip
open Filter PrincipalPart LimitFill LimitDouble LimitPeriodic EdgeFactors
open EdgeResidue ResidueParameter StepRate PrincipalRatios Complex
open scoped Topology Real

variable {f : Face} {k : ℂ}

theorem recurs (f : Face) (i : Bool) : Recurs i f :=
  fun _ hz => StepFinal.recurrence i f hz

theorem propagate (hk : 0 < k.re) (hh : Regular (k-1) (error f)) :
    Regular k (error f) := by
  obtain ⟨g,hg,he⟩ := hh
  have hd : Differentiable ℂ (fun z => den f z) := by cases f <;> simp only [den] <;> fun_prop
  have hn : Differentiable ℂ (fun z => num true f z) := by cases f <;> simp only [num] <;> fun_prop
  have ht : Tendsto (fun z : ℂ => z-1) (𝓝[≠] k) (𝓝[≠] (k-1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.sub continuous_const).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using fun h => hz (sub_left_inj.mp h)
  refine ⟨fun z => den f z * g (z-1) / num true f z,
    ((hd.analyticAt _).mul (hg.comp (f := fun z => z-1)
      (analyticAt_id.sub analyticAt_const))).div (hn.analyticAt _) (nz f hk),?_⟩
  filter_upwards [CrossBasic.nearby (k := k) (by linarith),ht.eventually he,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds hk)]
      with z hz hg' hp
  have hp' : 0 < z.re := hp
  rw [eq_div_iff (nz f hp'),mul_comm,← step (recurs f) hz hp',hg']

theorem clear (h : ∀ {k : ℂ}, -1 < k.re → k.re ≤ 0 → Regular k (error f)) :
    Clears f := by
  intro k hk
  obtain ⟨n,hn⟩ := exists_nat_ge k.re
  induction n generalizing k with
  | zero => exact h hk (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt k.re 0 with he|he
    · exact h hk he
    apply propagate he
    apply ih
    · simp;linarith
    · simp;push_cast at hn;linarith

theorem pair : CrossHalf.Pair := fun _ hk => LimitPair.pair (recurs .pair) hk

theorem radial (hk : k ∈ domain) :
    amplitude true .radial k = 2*cos (π*k)*amplitude false .radial k := by
  obtain ⟨F,hF,h₀,he⟩ := CrossRadial.defect_zero (VerticalTransport.radial_zero (recurs _ false))
  apply LimitOther.radial (recurs _) (clear (fun hl hu => CrossRadial.regular pair hl hu)) _ hk
  exact (value hF he).trans h₀

end Cue.LimitStrip
