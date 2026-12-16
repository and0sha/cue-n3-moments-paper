import Cue.SeriesBound

/-! # Holomorphic dependence on k of every w-jet of the cleared transform

A single contour works on an open k-disk. Its integrand is bounded
uniformly, by a compact bound on the tests after every Mellin shift. -/
noncomputable section
namespace Cue.SeriesTaylor
open MeasureTheory Set Filter Metric EdgeResidue SeriesBound
open scoped Topology NNReal

theorem analytic {k p : ℂ} {n : ℕ} (i : Bool) (hk : -1 < k.re) (hp : p.re+n = 1) (m : ℕ) :
    AnalyticAt ℂ (fun z => Laurent.coeff p m (numerator i n z)) k := by
  classical
  obtain ⟨U,B,ho,hu,hs,hB⟩ := bound i hk hp
  let R : ℝ≥0 := 1/2
  have hR : 0 < R := by unfold R; norm_num
  have hr : (R : ℝ) = 1/2 := by simp [R]
  have ht (w : ℂ) (hw : w ∈ closedBall p (R:ℝ)) : 0 < w.re + n := by
    have hw' := (Complex.re_le_norm (p - w)).trans (by rw [← dist_eq_norm, dist_comm]; exact hw :
      ‖p-w‖ ≤ (R:ℝ))
    rw [Complex.sub_re,hr] at hw'
    linarith
  have hd (z : ℂ) (hz : z ∈ U) :
      DifferentiableOn ℂ (numerator i n z) (closedBall p (R : ℝ)) :=
    fun w hw => (numerator_w i (hs z hz) (ht w hw)).differentiableAt.differentiableWithinAt
  let γ := circleMap p (R:ℝ)
  have he (θ : ℝ) : dist (γ θ) p = (R:ℝ) :=
    circleMap_mem_sphere _ (show (0:ℝ) ≤ R from R.prop) _
  have hm (θ : ℝ) : γ θ ∈ closedBall p (R : ℝ) := (he θ).le
  have hn (θ : ℝ) : γ θ - p ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp ((he θ).symm ▸ (show (0:ℝ) < R from by rw [hr];norm_num)))
  let a (θ : ℝ) := deriv γ θ * ((1/(γ θ-p))^m * (γ θ-p)⁻¹)
  have hc : Continuous γ := by unfold γ; fun_prop
  have ha : Continuous a := by
    have hc' : Continuous (deriv γ) := by
      rw [show deriv γ = fun t => circleMap 0 R t * Complex.I from funext (deriv_circleMap _ _)]
      fun_prop
    exact hc'.mul (((continuous_const.div (hc.sub continuous_const) hn).pow m).mul
      ((hc.sub continuous_const).inv₀ hn))
  let F (z : ℂ) (θ : ℝ) := a θ * numerator i n z (γ θ)
  let G (z : ℂ) := if z ∈ U then F z else 0
  let μ := volume.restrict (Ioc (0:ℝ) (2*Real.pi))
  have hg (z : ℂ) : AEStronglyMeasurable (G z) μ := by
    unfold G
    split
    · rename_i hz
      exact (ha.mul ((hd z hz).continuousOn.comp_continuous hc hm)).aestronglyMeasurable
    exact aestronglyMeasurable_zero
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := 0) (b := 2*Real.pi)).exists_bound_of_continuousOn ha.continuousOn
  have hi : Integrable (fun _ => A * B) μ := integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have hi' : AnalyticAt ℂ (fun z => ∫ θ, G z θ ∂μ) k := by
    refine Outer.analytic_integral ho hg hi ?_ ?_ k hu
    · exact Eventually.of_forall fun θ => DifferentiableOn.congr
        (f := fun z => F z θ) (fun z hz =>
          (differentiableAt_const _).mul (hol i (hs z hz) (ht _ (hm θ))).differentiableAt
            |>.differentiableWithinAt)
        (by intro z hz; simp only [G, if_pos hz])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      intro z hz
      simp only [G,if_pos hz,F,norm_mul]
      exact mul_le_mul (hA θ (Ioc_subset_Icc_self hθ))
        (hB z hz _ (hr ▸ hm θ)) (norm_nonneg _) ((norm_nonneg _).trans (hA θ (Ioc_subset_Icc_self hθ)))
  apply (AnalyticAt.mul (analyticAt_const (v := (2*Real.pi*Complex.I : ℂ)⁻¹)) hi').congr
  filter_upwards [ho.mem_nhds hu] with z hz
  rw [Laurent.coeff_eq ((hd z hz).hasFPowerSeriesOnBall hR).hasFPowerSeriesAt,
    FormalMultilinearSeries.coeff,show (1 : Fin m → ℂ) = fun _ => 1 from rfl,
    cauchyPowerSeries_apply,circleIntegral,
    intervalIntegral.integral_of_le (by positivity)]
  simp only [Pi.mul_apply,smul_eq_mul,G,if_pos hz,F,a,γ,μ,mul_assoc]

end Cue.SeriesTaylor
