import Cue.CompleteRatios
import Cue.NoZeroTrig

/-! Cancellation at the origin of the trigonometric factors for the
exterior pair and radial coefficients. -/
noncomputable section
namespace Cue.NoZeroStart
open Complex Filter EdgeResidue PrincipalPart NoZeroTrig
open scoped Topology Real

private def U (z : ℂ) := cos (2*(π*z))
private def V (z : ℂ) := sin (3*(π*z))

private theorem hs : CrossPair.S 0 = 0 := by simp [CrossPair.S]
private theorem hv : V 0 = 0 := by simp [V]
private theorem ds : AnalyticAt ℂ (dslope CrossPair.S 0) 0 :=
  SeriesStrip.next (CrossPair.analytic_S 0)

theorem pair : Regular 0 (fun z => T .pair z * amplitude false .pair z) := by
  obtain ⟨H,hH,he⟩ := LimitDouble.factor (LimitStrip.recurs _ false)
  have hu : AnalyticAt ℂ U 0 :=
    (show Differentiable ℂ U by unfold U;fun_prop).analyticAt _
  refine ⟨_,(hu.div (ds.pow 2) (pow_ne_zero _ (CrossPair.S_deriv hs))).mul hH,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (ds.continuousAt.eventually_ne (CrossPair.S_deriv hs)).filter_mono nhdsWithin_le_nhds]
    with z hz hz' hd
  change U z / CrossPair.S z ^ 2 * amplitude false .pair z =
    U z / (dslope CrossPair.S 0 z)^2 * H z
  have hn : z ≠ 0 := hz'
  rw [hz,← SeriesStrip.peel hs z,sub_zero]
  field_simp

theorem radial : Regular 0 (fun z => T .radial z * amplitude false .radial z) := by
  obtain ⟨H,hH,he⟩ := VerticalTransport.radial_zero (LimitStrip.recurs _ false)
  have ha : AnalyticAt ℂ V 0 :=
    (show Differentiable ℂ V by unfold V;fun_prop).analyticAt _
  refine ⟨_,(((CrossPair.analytic_T 0).mul (SeriesStrip.next ha)).div (ds.pow 3)
    (pow_ne_zero _ (CrossPair.S_deriv hs))).mul hH,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    (ds.continuousAt.eventually_ne (CrossPair.S_deriv hs)).filter_mono nhdsWithin_le_nhds]
    with z hz hz' hd
  change CrossPair.T z * V z / CrossPair.S z ^ 3 * amplitude false .radial z =
    CrossPair.T z * dslope V 0 z / (dslope CrossPair.S 0 z)^3 * H z
  have hn : z ≠ 0 := hz'
  rw [hz,← SeriesStrip.peel hs z,← SeriesStrip.peel hv z,sub_zero]
  field_simp

end Cue.NoZeroStart
