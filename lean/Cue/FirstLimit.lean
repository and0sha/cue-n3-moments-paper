import Cue.FirstBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Dominated convergence and positivity on the full limiting space -/
noncomputable section
namespace Cue.FirstLimit
open FirstBound Complex ZeroLocus MeasureTheory Set Filter
open scoped Topology Real

theorem haar : (volume : Measure Angles).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  infer_instance

attribute [local instance] haar

theorem dim : Module.finrank ℝ Angles = 3 := by
  simp [Angles,Module.finrank_prod]

theorem integrable_bound {k : ℂ} (hk : k.re < -9/2) : Integrable (bound k) := by
  have h : Integrable (fun p : Angles => (1+‖p‖)^(2*k.re+6)) := by
    simpa only [neg_neg] using (integrable_one_add_norm
      (μ := (volume : Measure Angles)) (r := -(2*k.re+6)) (by rw [dim]; norm_num; linarith))
  apply ((h.div_const ((1+π)^(2*k.re+6))).const_mul 64).congr
  filter_upwards with p
  rw [bound,Real.div_rpow (by positivity) (by positivity)]

def blown (k : ℂ) (h : ℝ) := (fun p : Angles => h • p) ⁻¹' centered |>.indicator (power k (scaled h))

theorem measurable (k : ℂ) {h : ℝ} (hh : 0 < h) : Measurable (blown k h) := by
  have hc : Continuous (scaled h) := by unfold scaled unit; fun_prop
  exact (continuous_power k (real_scaled hh) hc).measurable.indicator
    (measurableSet_Icc.preimage (measurable_const.smul measurable_id))

theorem dominated {k : ℂ} (hk : k.re < -9/2) {h : ℝ} (hh : 0 < h) (p : Angles) :
    ‖blown k h p‖ ≤ bound k p := by
  by_cases hp : h • p ∈ centered
  · rw [blown,indicator_of_mem (show p ∈ (fun p => h • p) ⁻¹' centered from hp)]
    exact majorant hk hh hp
  rw [blown,indicator_of_notMem (show p ∉ (fun p => h • p) ⁻¹' centered from hp),norm_zero,bound]
  positivity

theorem point (x : ℝ) : Tendsto (fun h => scaled h x) (𝓝[>] 0) (𝓝 (frozen x)) := by
  have hd : HasDerivAt (fun t : ℝ => unit (t*x)) (I*x) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).mul_const x).ofReal_comp
    simpa [unit] using (hh.const_mul I).cexp
  apply (tendsto_const_nhds (x := (1:ℂ)) |>.sub hd.tendsto_slope_zero_right).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hh)
  rw [scaled,zero_add,zero_mul,show unit 0 = 1 by simp [unit],real_smul,ofReal_inv]
  field_simp
  ring

theorem inside (p : Angles) : ∀ᶠ h : ℝ in 𝓝[>] 0, h • p ∈ centered := by
  have ht : Tendsto (fun h : ℝ => h • p) (𝓝[>] 0) (𝓝 (0:Angles)) := by
    simpa only [id_eq,zero_smul] using
      ((continuous_id.smul (continuous_const (y := p))).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with h hh
  rw [dist_zero_right,Prod.norm_def,Prod.norm_def,max_lt_iff,max_lt_iff,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have a := abs_le.mp hh.1.le
  have b := abs_le.mp hh.2.1.le
  have c := abs_le.mp hh.2.2.le
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

theorem limit (k : ℂ) (p : Angles) :
    Tendsto (fun h => blown k h p) (𝓝[>] 0) (𝓝 (power k frozen p)) := by
  have hd : Tendsto (fun h => D (scaled h) p) (𝓝[>] 0) (𝓝 (D frozen p)) :=
    (((point p.1).mul (point p.2.1)).add ((point p.1).mul (point p.2.2))).add
      ((point p.2.1).mul (point p.2.2))
  have hv : Tendsto (fun h => V (scaled h) p) (𝓝[>] 0) (𝓝 (V frozen p)) :=
    (((point p.1).sub (point p.2.1)).mul ((point p.1).sub (point p.2.2))).mul
      ((point p.2.1).sub (point p.2.2))
  have hp := Complex.continuousAt_ofReal_cpow_const (‖D frozen p‖^2) k (Or.inr
    (pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le (distances real_frozen p).1))))
  apply ((hp.tendsto.comp (hd.norm.pow 2)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hv.norm.pow 2))).congr'
  filter_upwards [inside p] with h hh
  exact (indicator_of_mem (show p ∈ (fun p => h • p) ⁻¹' centered from hh) (power k (scaled h))).symm

theorem integrable {k : ℂ} (hk : k.re < -9/2) : Integrable (power k frozen) := by
  apply (integrable_bound hk).mono'
    (continuous_power k real_frozen (by unfold frozen; fun_prop)).aestronglyMeasurable
  filter_upwards with p
  exact le_of_tendsto (limit k p).norm
    (Eventually.mono self_mem_nhdsWithin fun h hh => dominated hk hh p)

theorem tendsto {k : ℂ} (hk : k.re < -9/2) :
    Tendsto (fun h => ∫ p, blown k h p) (𝓝[>] 0) (𝓝 (∫ p, power k frozen p)) :=
  tendsto_integral_filter_of_dominated_convergence (bound k)
    (Eventually.mono self_mem_nhdsWithin fun _ hh => (measurable k hh).aestronglyMeasurable)
    (Eventually.mono self_mem_nhdsWithin fun _ hh => Eventually.of_forall (dominated hk hh))
    (integrable_bound hk) (Eventually.of_forall (limit k))

theorem positive {b : ℝ} (hb : b < -9/2) :
    0 < (∫ p, power b frozen p).re := by
  have hi := integrable (k := (b:ℂ)) hb
  have hre : (∫ p, (power b frozen p).re) = (∫ p, power b frozen p).re := integral_re hi
  rw [← hre]
  have he (p : Angles) : (power b frozen p).re = (‖D frozen p‖^2)^b * ‖V frozen p‖^2 := by
    rw [power,← ofReal_cpow (sq_nonneg _),← ofReal_mul,ofReal_re]
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0,1,2))
    (continuous_re.comp (continuous_power _ real_frozen (by unfold frozen; fun_prop))) hi.re
  · intro p
    rw [Function.comp_apply,he]
    exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _)
  · rw [Function.comp_apply,he]
    have hd := zero_lt_one.trans_le (distances real_frozen (0,1,2)).1
    refine mul_ne_zero (Real.rpow_pos_of_pos (pow_pos hd _) b).ne' (pow_ne_zero 2
      (norm_ne_zero_iff.mpr ?_))
    norm_num [V,gap,frozen,Complex.ext_iff]

end Cue.FirstLimit
