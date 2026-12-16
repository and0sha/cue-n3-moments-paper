import Cue.IContSplit

/-! # A single integrability check at w=1 suffices for all positive Mellin orders. -/
noncomputable section
namespace Cue.IContInterior

open IContBase IContSplit InnerFactor MeasureTheory Set Filter Mellin
open scoped Topology ContDiff

variable {f F : Z → ℂ} {w : ℂ}

theorem smooth_integrable (hf : Near F) (hw : 0 < w.re) :
    Integrable ((Ioc (0:ℝ) 1 ×ˢ line).indicator (weight w (truncated F))) halfPlane := by
  have hc : ContinuousOn (truncated F) (Icc (0:ℝ) 1 ×ˢ line) :=
    fun z hz => (smooth_truncated hf z hz.2).continuousAt.continuousWithinAt
  have hp : IntegrableOn (fun y : ℝ => (y:ℂ)^(w-1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' (by
      rw [Complex.sub_re,Complex.one_re]; linarith)
  have hm : MeasurableSet line := measurableSet_Icc
  have hi : IntegrableOn (fun z : Z => (z.1:ℂ)^(w-1)) (Ioc (0:ℝ) 1 ×ˢ line) halfPlane := by
    rw [IntegrableOn,halfPlane,← Measure.prod_restrict,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    have hh : IntegrableOn (fun _ => (1:ℂ)) line :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    simpa only [mul_one] using Integrable.mul_prod hp hh
  apply (integrable_indicator_iff (measurableSet_Ioc.prod hm)).mpr
  exact hi.mul_continuousOn_of_subset hc (measurableSet_Ioc.prod hm)
    (isCompact_Icc.prod isCompact_Icc) (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))

theorem integrable (hf : Near F) (ho : Off f) (hm : Match f F)
    (hi : Integrable f halfPlane) (hw : 0 < w.re) :
    Integrable (weight w f) halfPlane := by
  have hn := (smooth_integrable hf hw).congr (near_eq ho hm w).symm
  let g (z : Z) := ((max (1/4:ℝ) z.1:ℝ):ℂ)^(w-1) * (1-cut z.1)
  have hp : Continuous g := by
    apply Continuous.mul _ (continuous_const.sub (smooth_cut.continuous.comp continuous_fst))
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ z.1))))).comp
        (f := fun p : Z => max (1/4:ℝ) p.1)
          (continuous_const.max continuous_fst).continuousAt
  have ha' : Integrable (region.indicator (fun z => f z * g z)) halfPlane :=
    (integrable_indicator_iff compact_region.measurableSet).mpr
      (hi.integrableOn.mul_continuousOn hp.continuousOn compact_region)
  refine (hn.add ha').congr ?_
  filter_upwards [ConeMajorant.almost 1] with z hz
  rw [Pi.add_apply]
  by_cases hx : z ∈ region
  · rw [indicator_of_mem hx]
    rcases le_total (1/4:ℝ) z.1 with hy|hy
    · unfold g weight
      rw [max_eq_right hy]
      ring
    simp [g,at_zero (show |z.1| ≤ 1/4 by rwa [abs_of_pos hz.1])]
  simp [indicator_of_notMem hx,weight,ho z hz.1 hx]

theorem continuation (hf : Near F) (ho : Off f) (hm : Match f F)
    (hi : Integrable f halfPlane) : Extends (integralW f) (AC f F) :=
  extends_integral hf ho hm (fun _ => integrable hf ho hm hi)

theorem residue (hf : Near F) (hi : Integrable f halfPlane) (n : ℕ) :
    Endpoint.HasResidue (AC f F) (-↑n)
      ((deriv^[n] (profile (truncated F))) 0 / (n.factorial:ℂ)) := by
  simpa [AC] using (Endpoint.residue_nonpos (smooth_profile (smooth_truncated hf)) n).add
    (Endpoint.zero_residue (interior_entire hi _))

end Cue.IContInterior
