import Cue.ExteriorCircle

/-! # Transporting a vanishing derivative through a circle average -/
noncomputable section
namespace Cue.ExteriorMeanZero
open Complex Filter Metric Set MeasureTheory
open scoped Topology Real

theorem integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {g : X → ℝ} {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ z ∈ ball p r, AEStronglyMeasurable (F z) μ)
    (hg : Integrable g μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) (ball p r))
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ ball p r, ‖F z x‖ ≤ g x)
    (he : ∀ x, deriv (fun z => F z x) p = 0) :
    HasDerivAt (fun z => ∫ x, F z x ∂μ) 0 p := by
  have hr' := half_pos hr
  have hinc : ∀ w ∈ ball p (r/2), closedBall w (r/2) ⊆ ball p r := by
    intro w hw
    exact closedBall_subset_ball' (by linarith [mem_ball.mp hw] : r/2 + dist w p < r)
  let F' (w : ℂ) (x : X) := deriv (fun y => F y x) w
  have hz : F' p = fun _ => 0 := funext he
  have hm' : AEStronglyMeasurable (F' p) μ := by rw [hz];exact aestronglyMeasurable_zero
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ ball p (r/2), ‖F' w x‖ ≤ g x / (r/2) := by
    filter_upwards [hd,hb] with x hx hbx w hw
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      (hx.diffContOnCl_ball (hinc w hw)) fun y hy =>
        hbx _ (hinc w hw (sphere_subset_closedBall hy))
  have hi := hg.mono' (hm p (mem_ball_self hr)) (hb.mono fun x hx => hx p (mem_ball_self hr))
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ ball p (r/2),
      HasDerivAt (fun y => F y x) (F' w x) w := by
    filter_upwards [hd] with x hx w hw
    exact (hx.differentiableAt
      (isOpen_ball.mem_nhds (hinc w hw (mem_closedBall_self hr'.le)))).hasDerivAt
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds p hr') ((show ∀ᶠ z in 𝓝 p, z ∈ ball p r from ball_mem_nhds p hr).mono hm) hi hm' hbound
    (hg.div_const (r / 2)) hdiff).2
  simpa only [hz,integral_zero] using h

theorem circle {F : ℂ → ℂ → ℂ} {p k : ℂ} {C R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hc : ∀ w ∈ ball p r, ContinuousOn (F w) (sphere k R))
    (hd : ∀ z ∈ sphere k R, DifferentiableOn ℂ (fun w => F w z) (ball p r))
    (hb : ∀ z ∈ sphere k R, ∀ w ∈ ball p r, ‖F w z‖ ≤ C)
    (he : ∀ z ∈ sphere k R, deriv (fun w => F w z) p = 0) :
    deriv (fun w => Real.circleAverage (F w) k R) p = 0 := by
  let G (w : ℂ) (t : ℝ) := F w (circleMap k R t)
  have hm (w : ℂ) (h : w ∈ ball p r) :
      AEStronglyMeasurable (G w) (volume.restrict (Ioc 0 (2*π))) :=
    ((hc w h).comp_continuous (continuous_circleMap _ _)
      (circleMap_mem_sphere k hR.le)).aestronglyMeasurable
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 (2*π)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have ht := integral hr hm hi
    (ae_of_all _ (fun t => hd _ (circleMap_mem_sphere k hR.le t)))
    (ae_of_all _ (fun t => hb _ (circleMap_mem_sphere k hR.le t)))
    (fun t => he _ (circleMap_mem_sphere k hR.le t))
  simpa only [Real.circleAverage_def,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*π by positivity),real_smul,G,mul_zero,ofReal_inv] using
    (ht.const_mul (((2*π:ℝ)⁻¹):ℂ)).deriv

end Cue.ExteriorMeanZero
