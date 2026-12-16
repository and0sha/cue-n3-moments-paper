import Cue.LimitDouble
import Cue.EdgeResonance

/-! # Continuing the scalar recurrence to the left
The depth 26 supplies a single quotient representation on the strip
−6 < Re k < 1. The recurrence is extended as an equality of punctured
germs, so isolated indicial denominator zeros do not obstruct it. -/
noncomputable section
namespace Cue.VerticalTransportStrip
open EdgeFactors EdgeResidue ResidueParameter StepRate Cone Filter Complex
open scoped Topology

def A (f : Face) := answer false f 26

def strip := {z : ℂ | -5 < z.re} ∩ {z : ℂ | z.re < 1}

variable {f : Face} {k : ℂ}

theorem parameter (f : Face) (hk : k.re < 1) : 0 < (root f k).re+((26:ℕ):ℝ) := by
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith

theorem agree (f : Face) (hk : -1 < k.re) (hu : k.re < 1) :
    amplitude false f =ᶠ[𝓝[≠] k] A f := by
  filter_upwards [EdgeResonance.isolated f 26 k,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds hk),
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_re continuous_const).mem_nhds hu)]
      with z hz hl hu'
  exact amp_eq false hl (parameter f hu') hz

theorem analytic (f : Face) (hl : -6 < k.re) (hu : k.re < 1) :
    AnalyticAt ℂ (fun z => numerator false 26 z (root f z)) k := by
  by_cases h : -1 < k.re
  · exact numerator_k false h (parameter f hu)
  refine FirstTransfer.num_k (diff_root f) ⟨hl,lt_of_le_of_lt (not_lt.mp h) (by norm_num)⟩ 26 ?_
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith

theorem meromorphic (f : Face) (hl : -6 < k.re) (hu : k.re < 1) :
    MeromorphicAt (A f) k :=
  (analytic f hl hu).meromorphicAt.div ((diff_k f 26).analyticAt k).meromorphicAt

theorem den_diff (f : Face) : Differentiable ℂ (den f) := by
  cases f <;> unfold den <;> fun_prop

theorem num_diff (f : Face) : Differentiable ℂ (num false f) := by
  cases f <;> unfold num <;> fun_prop

theorem recurrence (hr : LimitDouble.Recurs false f) (hk : k ∈ strip) :
    ∀ᶠ z in 𝓝[≠] k, den f z * A f (z-1) = num false f z * A f z := by
  have hc : IsPreconnected strip :=
    ((convex_halfSpace_gt reLm.isLinear (-5)).inter
      (convex_halfSpace_lt reLm.isLinear 1)).isPreconnected
  have h₁ : MeromorphicOn (fun z => den f z * A f (z-1)) strip := by
    intro z hz
    obtain ⟨hl,hu⟩ := hz
    change -5 < z.re at hl
    change z.re < 1 at hu
    have h : MeromorphicAt (fun y => A f (y-1)) z :=
      (meromorphic f (k := z-1) (by simp;linarith) (by simp;linarith)).comp_analyticAt
        (g := fun y => y-1) (analyticAt_id.sub analyticAt_const)
    exact ((den_diff f).analyticAt z).meromorphicAt.mul h
  have h₂ : MeromorphicOn (fun z => num false f z * A f z) strip := by
    intro z hz
    exact ((num_diff f).analyticAt z).meromorphicAt.mul
      (meromorphic f ((by norm_num : (-6:ℝ)< -5).trans hz.1) hz.2)
  let p := (1/2:ℂ)+I
  apply ResidueWindow.continue_on hc h₁ h₂ (show p ∈ strip by norm_num [p,strip]) _ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 0 < p.re by norm_num [p]),(isOpen_lt continuous_re continuous_const).mem_nhds
    (show p.re < 1 by norm_num [p]),continuous_im.continuousAt.eventually_ne
    (show p.im ≠ 0 by norm_num [p])] with z hz hu hi
  have hl : 0 < z.re := hz
  have hu' : z.re < 1 := hu
  have hd : z ∈ domain := ⟨by linarith,off_axis hi⟩
  have hd' : z-1 ∈ domain := ⟨by simp;linarith,off_axis (by simpa using hi)⟩
  have he := hr z hd hl
  rw [amp_eq false hd'.1 (parameter f (by simp;linarith)) (nonzero _ _ hd'),
      amp_eq false hd.1 (parameter f hu') (nonzero _ _ hd)] at he
  exact he

end Cue.VerticalTransportStrip
