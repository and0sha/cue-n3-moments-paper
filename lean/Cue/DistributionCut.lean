import Cue.DistributionVarying

/-! # From interval tests to compactly supported tests on the half-line -/
noncomputable section
namespace Cue.DistributionCut
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis DistributionVarying
open scoped Topology ContDiff Distributions

variable {l r : ℝ} {φ : ℝ → ℂ}

theorem zero (h : TestFamily.Test l r φ) {x : ℝ} (hx : x ∉ Ioo l r) :
    (Ioo l r).indicator φ =ᶠ[𝓝 x] 0 := by
  have hz (hz : φ =ᶠ[𝓝 x] 0) : (Ioo l r).indicator φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with t ht
    by_cases hh : t ∈ Ioo l r
    · rwa [indicator_of_mem hh]
    · exact indicator_of_notMem hh _
  rcases lt_trichotomy x l with hl|hl|hl
  · filter_upwards [gt_mem_nhds hl] with t ht
    exact indicator_of_notMem (fun he : t ∈ Ioo l r => not_lt.mpr (le_of_lt ht) he.1) _
  · exact hz (hl.symm ▸ h.2.1)
  rcases lt_trichotomy x r with hr|hr|hr
  · exact (hx ⟨hl,hr⟩).elim
  · exact hz (hr.symm ▸ h.2.2)
  filter_upwards [lt_mem_nhds hr] with t ht
  exact indicator_of_notMem (fun he : t ∈ Ioo l r => not_lt.mpr (le_of_lt ht) he.2) _

theorem supported (h : TestFamily.Test l r φ) :
    tsupport ((Ioo l r).indicator φ) ⊆ Ioo l r := by
  intro x hx
  by_contra hn
  exact (notMem_tsupport_iff_eventuallyEq.mpr (zero h hn)) hx

def cut (hl : 0 < l) (h : TestFamily.Test l r φ) : Test := by
  have hs := supported h
  refine ⟨(Ioo l r).indicator φ,?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Ioo_subset_Icc_self),fun _ ht => hl.trans (hs ht).1⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ioo l r
  · apply h.1.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using indicator_of_mem ht _
  · exact contDiffAt_const.congr_of_eventuallyEq (zero h hx)

theorem finite (hl : 0 < l) {f : ℂ → ℝ → ℂ} (h : TestFamily.Family l r f) :
    FiniteTest axis (fun z => cut hl (h.test z)) := by
  induction h with
  | @term g φ hg hp =>
    convert FiniteTest.term hg (cut hl hp) using 1
    funext z
    exact TestFunction.ext (fun t => indicator_const_mul _ _ _ _)
  | @add f g hf hg hi hj =>
    convert hi.add hj using 1
    funext z
    exact TestFunction.ext (congrFun (indicator_add _ _ _))

theorem promote {f : ℂ → Test} (hl : 0 < l)
    (h : TestFamily.Family l r (fun z => ⇑(f z))) (hs : ∀ z, tsupport (f z) ⊆ Ioo l r) :
    FiniteTest axis f := by
  convert finite hl h using 1
  funext z
  have he : (Ioo l r).indicator (f z) = (f z) :=
    indicator_eq_self.mpr ((subset_closure (s := Function.support (f z))).trans (hs z))
  exact TestFunction.ext (congrFun he.symm)

end Cue.DistributionCut
