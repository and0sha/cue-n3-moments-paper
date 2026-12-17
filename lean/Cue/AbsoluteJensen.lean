import Cue.AbsoluteDecay
import Mathlib.Analysis.Complex.JensenFormula

/-! # Transfer of exponential decay from a circle to its center

Jensen's formula bounds the logarithm at the center by the integral
of the positive part of the boundary logarithm. Pointwise decay and
a single exponential bound suffice. No uniform choice of a Frobenius
radius as a function of the parameter is required. -/
noncomputable section
namespace Cue.AbsoluteJensen
open Real Metric Filter Set MeasureTheory MeromorphicOn AbsoluteDecay
open scoped Topology

variable {c : ℂ} {R : ℝ} {F : ℝ → ℂ → ℂ} {g : ℂ → ℂ}

def Growth (s : Set ℂ) (F : ℝ → ℂ → ℂ) :=
  ∃ A : ℝ, ∀ᶠ x in atTop, ∀ z ∈ s, ‖F x z‖ ≤ Real.exp (A*x)

theorem continuous {s : Set ℂ} (hg : ContinuousOn g s) :
    ContinuousOn (fun z => posLog ‖g z‖) s := by
  simp_rw [posLog_eq_log_max_one (norm_nonneg _)]
  have hc : ContinuousOn (fun z => max 1 ‖g z‖) s := by fun_prop
  exact hc.log fun _ _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

theorem jensen (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hn : g c ≠ 0) :
    log ‖g c‖ ≤ circleAverage (fun z => posLog ‖g z‖) c R := by
  have ha := hg c (mem_closedBall_self hR.le)
  have ho : meromorphicOrderAt g c = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero ha.meromorphicAt).mp
      ⟨_,hn,ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hm : MeromorphicOn g (closedBall c |R|) := by
    rw [abs_of_pos hR]; exact hg.meromorphicOn
  have he := hm.circleAverage_log_norm hR.ne'
  rw [abs_of_pos hR,divisor_apply hg.meromorphicOn (mem_closedBall_self hR.le),
    ho,ha.meromorphicTrailingCoeffAt_of_ne_zero hn] at he
  apply le_trans _ (circleAverage_mono
    (circleIntegrable_log_norm_meromorphicOn (show MeromorphicOn g (sphere c |R|) from
      fun z hz => hm z (sphere_subset_closedBall hz)))
    (ContinuousOn.circleIntegrable hR.le
      (continuous (hg.continuousOn.mono sphere_subset_closedBall)))
    (fun _ _ => le_max_right _ _))
  rw [he]
  simp only [WithTop.untop₀_zero,Int.cast_zero,zero_mul,add_zero,le_add_iff_nonneg_left]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall c R
  · by_cases hx : u = c
    · simp [hx]
    have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
    have h : ‖c-u‖ ≤ R := by rw [← dist_eq_norm,dist_comm];exact mem_closedBall.mp hu
    have hd : 0 ≤ divisor g (closedBall c R) u := hg.divisor_nonneg u
    exact mul_nonneg (by exact_mod_cast hd)
      (Real.log_nonneg (by rw [← div_eq_mul_inv];exact (one_le_div hp).mpr h))
  simp [hu]

theorem bound_log {z : ℂ} {x A : ℝ} (hx : 0 < x) (hz : ‖z‖ ≤ Real.exp (A*x)) :
    ‖posLog ‖z‖ / x‖ ≤ max 0 A := by
  rw [Real.norm_of_nonneg (div_nonneg posLog_nonneg hx.le),div_le_iff₀ hx]
  apply (posLog_le_posLog (norm_nonneg _) hz).trans
  rw [posLog_def,Real.log_exp,max_mul_of_nonneg _ _ hx.le,zero_mul]

theorem averaged (hR : 0 < R) (hg : Growth (sphere c R) F)
    (hc : ∀ᶠ x in atTop, ContinuousOn (F x) (sphere c R))
    (hp : ∀ z ∈ sphere c R, Tendsto (fun x => F x z) atTop (𝓝 0)) :
    Tendsto (fun x => circleAverage (fun z => posLog ‖F x z‖) c R / x) atTop (𝓝 0) := by
  obtain ⟨A,ha⟩ := hg
  let G (x θ : ℝ) := posLog ‖F x (circleMap c R θ)‖ / x
  have h : Tendsto (fun x => ∫ θ in (0:ℝ)..2*π, G x θ) atTop
      (𝓝 (∫ _ in (0:ℝ)..2*π, (0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max 0 A)
    · filter_upwards [hc] with x hcx
      exact (((continuous hcx).comp_continuous (continuous_circleMap _ _)
        (circleMap_mem_sphere c hR.le)).div_const x).aestronglyMeasurable
    · filter_upwards [ha,eventually_gt_atTop 0] with x hax hx
      filter_upwards with θ
      exact fun _ => bound_log hx (hax _ (circleMap_mem_sphere c hR.le θ))
    · exact intervalIntegrable_const
    · filter_upwards with θ
      intro _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hp _ (circleMap_mem_sphere c hR.le θ)).norm.eventually_lt_const
        (by simp : ‖(0:ℂ)‖ < 1)] with x hx
      unfold G
      rw [(posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (norm_nonneg _)];exact hx.le),zero_div]
  rw [intervalIntegral.integral_zero] at h
  have he := h.const_mul (2*π)⁻¹
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun x => ?_)
  simp only [G,intervalIntegral.integral_div,circleAverage,smul_eq_mul,mul_div_assoc]

theorem transfer (hR : 0 < R) (hg : Growth (sphere c R) F)
    (hc : ∀ᶠ x in atTop, AnalyticOnNhd ℂ (F x) (closedBall c R))
    (hp : ∀ z ∈ sphere c R, Small (fun x => F x z)) :
    ∀ᶠ x in atTop, ‖F x c‖ ≤ Real.exp (-x/8) := by
  let H (x : ℝ) (z : ℂ) := W (1/4) x * F x z
  obtain ⟨A,ha⟩ := hg
  have hb : Growth (sphere c R) H := by
    refine ⟨1/4+A,?_⟩
    filter_upwards [ha] with x hx
    intro z hz
    unfold H
    rw [norm_mul,w_norm,add_mul,Real.exp_add]
    norm_num
    exact mul_le_mul_of_nonneg_left (hx z hz) (Real.exp_pos _).le
  have hh : ∀ᶠ x in atTop, AnalyticOnNhd ℂ (H x) (closedBall c R) :=
    hc.mono fun x hx z hz => analyticAt_const.mul (hx z hz)
  have ht := averaged hR hb
    (hh.mono fun _ hx => hx.continuousOn.mono sphere_subset_closedBall) hp
  filter_upwards [hh,ht.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num),
    eventually_gt_atTop 0] with x hx hl hx'
  by_cases hz : F x c = 0
  · rw [hz,norm_zero];exact (Real.exp_pos _).le
  have hj := (jensen hR hx (mul_ne_zero (Complex.exp_ne_zero _) hz)).trans
    ((div_lt_iff₀ hx').mp hl).le
  change Real.log ‖W (1/4) x * F x c‖ ≤ _ at hj
  rw [norm_mul,w_norm,Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr hz),Real.log_exp] at hj
  norm_num at hj
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mp (by linarith)

theorem vanish (hR : 0 < R) (hg : Growth (sphere c R) F)
    (hc : ∀ᶠ x in atTop, AnalyticOnNhd ℂ (F x) (closedBall c R))
    (hp : ∀ z ∈ sphere c R, Small (fun x => F x z)) :
    Tendsto (fun x => F x c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (transfer hR hg hc hp) ?_
  apply Real.tendsto_exp_atBot.comp
  simpa only [div_eq_inv_mul,neg_mul,mul_neg] using
    (tendsto_const_mul_atBot_of_neg (show -(8:ℝ)⁻¹ < 0 by norm_num)).mpr
      (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop)

end Cue.AbsoluteJensen
