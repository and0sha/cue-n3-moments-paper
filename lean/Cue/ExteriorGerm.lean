import Cue.ExteriorTransfer

/-! # A genuine exterior Frobenius expansion at every nonresonant parameter

Away from t = 0 all four cut-off modes are locally integrable even for
large negative real parts. The difference vanishes on a right neighborhood
of zero and hence has an entire Mellin transform. -/
noncomputable section
namespace Cue.ExteriorGerm
open Complex Filter Set MeasureTheory Cone Frobenius WeylCutoff ResiduePhysical
open BasisModes BasisPhysical ResidueWindow Asymptotics
open scoped Topology ContDiff

variable {k : ℂ} {e : Expansion}

def Matches (k : ℂ) (e : Expansion) :=
  (fun t : ℝ => Physical.original k (1+t)) =ᶠ[𝓝[>] 0] e.physical k

theorem realize (hk : Nonresonant k) :
    ∃ c : BasisRoots.Family, ∃ h : Normalized c, ∃ v : Fin 6 → ℂ,
      Realizes k c false v ∧ Matches k (pack h 1 v) := by
  obtain ⟨c,h,hs⟩ := fundamental_of_nonresonant hk
  obtain ⟨v,hv⟩ := hs false (fun t => Physical.original k (1+sign false*t))
    (OrdFinal.physical (Or.inr rfl))
  refine ⟨c,h,v,hv,?_⟩
  simpa only [Matches,sign,Bool.false_eq_true,if_false,one_mul] using
    expand h (k := k) (i := false) hv

theorem mode_local (p : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    LocallyIntegrableOn (mode p f) (Ioi 0) := by
  let g := fun t : ℝ => (t:ℂ)^(-p)*f t
  have hc : ContinuousOn g (Ioi 0) := by
    intro t ht
    exact ((BasisModes.power (-p) (show 0 < t from ht)).continuousAt.mul
      hf.continuous.continuousAt).continuousWithinAt
  have he : mode p f = (Ioc 0 1).indicator g := by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) 1 <;> simp [mode,g,h]
  rw [he]
  intro t ht
  have hl : LocallyIntegrableOn g (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  obtain ⟨U,hU,hi⟩ := hl t ht
  exact ⟨U,hU,hi.indicator measurableSet_Ioc⟩

theorem exact_tail (h : Matches k e) (b : ℝ) :
    finite b (physical false χ k) k e := by
  have hc : ContinuousOn (fun t : ℝ => Physical.original k (1+sign false*t)) (Ioi 0) := by
    intro t ht
    have hp : 1 < 1+sign false*t := by simpa [sign] using (show 0 < t from ht)
    exact ((FirstWeight.continuous hp k).comp
      (f := fun t => 1+sign false*t) (by fun_prop)).continuousWithinAt
  have hm : LocallyIntegrableOn (e.physical k) (Ioi 0) :=
    (((mode_local 0 e.h₀).add (mode_local (w₄ k) e.h₄)).add (mode_local (w₃ k) e.h₃)).add
      (mode_local (w₂ k) e.h₂)
  refine ⟨((smooth.continuous.continuousOn.mul hc).locallyIntegrableOn
    measurableSet_Ioi).sub hm,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    simp [physical,Strip.physical,away (show 1/2 ≤ t by linarith),Expansion.physical,
      mode,indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun hx => ht.not_ge hx.2)]
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [h,near.filter_mono nhdsWithin_le_nhds] with t he ht
    simp only [physical,Strip.physical,sign,Bool.false_eq_true,if_false,ht,one_mul,
      he,sub_self,norm_zero,zero_mul,le_refl]

end Cue.ExteriorGerm
