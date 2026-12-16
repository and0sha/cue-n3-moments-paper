import Cue.Equation
import Cue.Exterior

/-!
# Natural moments, including the two critical radii

The integer power removes every branch singularity of the Weyl integrand.
Complexify the log-radius in the two factors of the norm square separately.
In the second factor only the coefficients are conjugated. This gives an
entire integral and hence a real-analytic residual. The classical equation
on the exterior half-line now determines that residual everywhere.
-/

noncomputable section
namespace Cue.Integer
open Torus ZeroLocus MeasureTheory Set Filter Complex Metric
open scoped Topology ComplexConjugate

private def quad (z b c : ℂ) :=
  3 - 2 * (exp (z/2) * b) + exp (z/2)^2 * c

private theorem quad_real (t : ℝ) (a : Angles) :
    A (t,a) = quad t (e₁ (0,a)) (e₂ (0,a)) := by
  simp only [quad, A, e₁, e₂, x₁, x₂, x₃, x_scale t]
  ring

private theorem quad_conj (t : ℝ) (b c : ℂ) :
    conj (quad t b c) = quad t (conj b) (conj c) := by
  simp only [quad, map_add, map_sub, map_ofNat, map_mul, map_pow, ← exp_conj,
    map_div₀, conj_ofReal]

private def integrand (n : ℕ) (z : ℂ) (a : Angles) :=
  (quad z (e₁ (0,a)) (e₂ (0,a)) *
    quad z (conj (e₁ (0,a))) (conj (e₂ (0,a)))) ^ n *
      ((‖Δ (0,a)‖^2 : ℝ) : ℂ)

/-- Entire extension of the normalized n-th moment in logarithmic radius. -/
def entireMoment (n : ℕ) (z : ℂ) :=
  (9 : ℂ)^(-(n:ℂ)) / (6 * (2 * (Real.pi:ℂ))^3) * ∫ a in cube, integrand n z a

theorem entireMoment_real (n : ℕ) (t : ℝ) : entireMoment n t = Haar.moment t n := by
  unfold entireMoment Haar.moment Haar.powerIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  simp only [integrand, Complex.sq_norm, ← mul_conj, cpow_natCast, quad_real, quad_conj]

private theorem joint (n : ℕ) :
    Continuous (fun p : ℂ × Angles => integrand n p.1 p.2) := by
  have h : Continuous (fun p : ℂ × Angles => ((0 : ℝ), p.2)) :=
    continuous_const.prodMk continuous_snd
  have h₁ : Continuous (fun p : ℂ × Angles => e₁ (0,p.2)) :=
    (smooth_e₁ (n := 1)).continuous.comp h
  have h₂ : Continuous (fun p : ℂ × Angles => e₂ (0,p.2)) :=
    (smooth_e₂ (n := 1)).continuous.comp h
  have hΔ : Continuous (fun p : ℂ × Angles => Δ (0,p.2)) :=
    (smooth_Δ (n := 1)).continuous.comp h
  unfold integrand quad
  fun_prop

theorem entireMoment_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℂ (entireMoment n) z := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod cube_compact).exists_bound_of_continuousOn
    (joint n).continuousOn
  have hm (w : ℂ) : AEStronglyMeasurable (integrand n w) (volume.restrict cube) :=
    ((joint n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply AnalyticAt.mul analyticAt_const
  refine Outer.analytic_integral (U := ball z 1) isOpen_ball hm
    (integrableOn_const (C := C) cube_compact.measure_lt_top.ne) ?_ ?_ z (mem_ball_self zero_lt_one)
  · apply Eventually.of_forall
    intro a
    apply Differentiable.differentiableOn
    unfold integrand quad
    fun_prop
  · filter_upwards [ae_restrict_mem cube_compact.measurableSet] with a ha w hw
    exact hC (w,a) ⟨ball_subset_closedBall hw,ha⟩

theorem moment_analytic (n : ℕ) (t : ℝ) :
    AnalyticAt ℝ (fun x => Haar.moment x n) t := by
  simp_rw [← entireMoment_real]
  exact ((entireMoment_analytic n t).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)

theorem moment_six (n : ℕ) (t : ℝ) :
    ContDiffAt ℝ 6 (fun x => Haar.moment x n) t :=
  (moment_analytic n t).contDiffAt

private theorem p_analytic (k : ℂ) (j : ℕ) (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => Gauge.p k j (exp x)) t := by
  have hd (q : Ring6) :
      Differentiable ℂ (fun z : ℂ => Period.atPoint (Gauge.coordinates k (exp z)) q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
      exact differentiable_const _
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a m ha =>
      simp only [map_mul]
      apply ha.mul
      simp only [Period.atPoint, MvPolynomial.eval₂Hom_X', Gauge.coordinates]
      fin_cases m <;> first | exact differentiable_exp | exact differentiable_const _
  exact ((hd Input.P[j]!.denote).analyticAt t).restrictScalars.comp (ofRealCLM.analyticAt t)

theorem residual_analytic (n : ℕ) (t : ℝ) :
    AnalyticAt ℝ (Equation.residual n) t := by
  have h (j : ℕ) : AnalyticAt ℝ (iteratedDeriv j (fun x => Haar.moment x n)) t := by
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact moment_analytic n t
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  unfold Equation.residual
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (p_analytic n i t).mul (h i)

/-- The actual order-six equation for every nonnegative integer, at
every real log-radius. This includes n = 0,1,2,3 and t = 0, log 9. -/
theorem equation (n : ℕ) (t : ℝ) : Equation.residual n t = 0 := by
  have ha : AnalyticOnNhd ℝ (Equation.residual n) univ :=
    fun x _ => residual_analytic n x
  have he : Equation.residual n =ᶠ[𝓝 (-1 : ℝ)] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact Equation.normalize n x (Exterior.equation Equation.ode n hx)
  exact congrFun (ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) t

end Cue.Integer
