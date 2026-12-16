import Cue.LastZeroLimit
import Cue.VerticalTransport

/-! # Removable triple discrepancy with zero center value -/
noncomputable section
namespace Cue.LastZero
open Filter PrincipalPart EdgeResidue Cone EdgeMellin Endpoint LimitFill LimitPeriodic
open scoped Topology

theorem outside (hr : LimitDouble.Recurs false .triple) :
    Tendsto (amplitude false .triple) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨H,hH,h⟩ := VerticalTransport.triple_zero hr
  have ha : ContinuousAt (fun z => (z-0)*H z) 0 :=
    (continuousAt_id.sub continuousAt_const).mul hH.continuousAt
  have ht := ha.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  exact (show Tendsto (fun z => (z-0)*H z) (𝓝[≠] 0) (𝓝 0) by simpa using ht).congr' (h.mono fun _ hw => hw.symm)

theorem zero (hr : LimitDouble.Recurs false .triple)
    (h : ∀ i : Bool, ∃ R : ℂ → ℂ, Tendsto R (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ z in 𝓝[≠] 0, HasResidue (transform i z) (w₃ z - 4) (R z)) :
    Regular 0 (error .triple) ∧ fill (error .triple) 0 = 0 := by
  have he' : error .triple = amplitude true .triple - amplitude false .triple := by
    funext z
    simp [error,PrincipalRatios.ratio]
  have ht : Tendsto (error .triple) (𝓝[≠] 0) (𝓝 0) := by
    have hs := ((LastZeroLimit.sum h).sub (outside hr)).sub (outside hr)
    rw [he']
    simpa [LastZeroDisk.S] using hs
  have hm : MeromorphicAt (error .triple) 0 := by
    rw [he']
    exact
      (EdgeResonance.meromorphic true .triple 0 (by norm_num [ResidueWindow.region])).sub
        (EdgeResonance.meromorphic false .triple 0 (by norm_num [ResidueWindow.region]))
  have hR : Regular 0 (error .triple) :=
    CrossBasic.removable hm ⟨1,ht.norm.eventually (ge_mem_nhds (by norm_num))⟩
  refine ⟨hR,?_⟩
  obtain ⟨g,hg,he⟩ := hR
  rw [value hg he]
  exact tendsto_nhds_unique hg.continuousAt.continuousWithinAt.tendsto (ht.congr' he)

end Cue.LastZero
