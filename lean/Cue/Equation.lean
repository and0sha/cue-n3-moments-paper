import Cue.Stokes
import Cue.Exterior
import Cue.Haar
import Cue.Outer
import Cue.WeakParts

/-!
The u equation in the coordinate t = log u. The derivative with
respect to t is exactly the Euler operator on the original ray.
All k-dependence of the operator is read from the certificate data.
-/

noncomputable section
namespace Cue.Equation
open ZeroLocus Torus MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem ode (k : ℂ) (hk : 3 < k.re) (t : ℝ) :
    ∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) *
      iteratedDeriv i (integrate (weight k)) t = 0 :=
  remove_factor Stokes.integrated k hk t

def residual (k : ℂ) (t : ℝ) :=
  ∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) *
    iteratedDeriv i (fun s => Haar.moment s k) t

theorem normalize (k : ℂ) (t : ℝ)
    (h : ∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) *
      iteratedDeriv i (integrate (weight k)) t = 0) :
    residual k t = 0 := by
  unfold residual
  simp_rw [Haar.moment_eq_weight, iteratedDeriv_const_mul_field, mul_left_comm (Gauge.p k _ _)]
  rw [← Finset.mul_sum, h, mul_zero]

/-- The classical ODE for the normalized Weyl integral, with no
excluded radius, including u = 1,5,9 and the parameter k = 4. -/
theorem classical {k : ℂ} (hk : 3 < k.re) (t : ℝ) : residual k t = 0 :=
  normalize k t (ode k hk t)

variable {l r : ℝ} {k : ℂ} {G : ℂ → ℝ → ℂ}

def integrand (G : ℂ → ℝ → ℂ) (k : ℂ) (p : Point) :=
  weight k p * G k p.1

private theorem joint (hG : Continuous (fun z : ℂ × ℝ => G z.1 z.2))
    {U : Set ℂ} (hu : ∀ z ∈ U, 0 < z.re) :
    ContinuousOn (fun z : ℂ × Point => integrand G z.1 z.2) (U ×ˢ (Icc l r ×ˢ cube)) := by
  let b : ℂ × Point → ℝ := fun z => Complex.normSq (A z.2)
  have hb : Continuous b :=
    Complex.continuous_normSq.comp ((smooth_A (n := 1)).continuous.comp continuous_snd)
  have hw : Continuous (fun p : Point => Δ p^2 / e₃ p^2) :=
    ((smooth_Δ (n := 1)).continuous.pow _).div ((smooth_e₃ (n := 1)).continuous.pow _)
      fun p => pow_ne_zero _ (e₃_ne p)
  simp only [integrand, weight, Complex.mul_conj]
  apply ContinuousOn.mul _ (hG.comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn
  apply ContinuousOn.mul (hw.comp continuous_snd).continuousOn
  intro z hz
  exact ((Complex.continuousAt_ofReal_cpow (b z) z.1 (.inl (hu z.1 hz.1))).comp
    (f := fun z => (b z,z.1)) (hb.prodMk continuous_fst).continuousAt).continuousWithinAt

theorem weak_analytic (hlr : l ≤ r)
    (hG : Continuous (fun z : ℂ × ℝ => G z.1 z.2))
    (hd : ∀ t, Differentiable ℂ (fun k => G k t))
    (hk : 0 < k.re) :
    AnalyticAt ℂ (fun z => ∫ t in l..r, integrate (weight z) t * G z t) k := by
  classical
  let K := Icc l r ×ˢ cube
  have hK : IsCompact K := isCompact_Icc.prod cube_compact
  obtain ⟨ρ,hρ,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk)
  have hu : ∀ z ∈ closedBall k ρ, 0 < z.re := fun _ hz => hs hz
  have hj := joint (l := l) (r := r) hG hu
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k ρ).prod hK).exists_bound_of_continuousOn hj
  have hi (z : ℂ) (hz : z ∈ closedBall k ρ) : IntegrableOn (integrand G z) K volume :=
    ContinuousOn.integrableOn_compact hK
      (hj.comp (f := fun p => (z,p)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => ⟨hz,h⟩))
  let F := fun z => if z ∈ closedBall k ρ then integrand G z else (0 : Point → ℂ)
  have ha : AnalyticOnNhd ℂ (fun z => ∫ p in K, F z p) (ball k ρ) := by
    apply Outer.analytic_integral (g := fun _ => C) isOpen_ball
    · intro z
      unfold F
      split
      · exact (hi _ ‹_›).aestronglyMeasurable
      · exact aestronglyMeasurable_zero
    · exact integrableOn_const hK.measure_lt_top.ne
    · filter_upwards with p
      have he : EqOn (fun z => F z p) (fun z => integrand G z p) (ball k ρ) :=
        fun _ h => by simp only [F, if_pos (ball_subset_closedBall h)]
      refine DifferentiableOn.congr ?_ he
      intro z hz
      have hn : z ≠ 0 := fun h => by have ht := hu z (ball_subset_closedBall hz); simp [h] at ht
      exact (((differentiableAt_const _).mul (differentiableAt_id.const_cpow (.inr hn))).mul
        (hd p.1 z)).differentiableWithinAt
    · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp z hz
      simp only [F, if_pos (ball_subset_closedBall hz)]
      exact hC (z,p) ⟨ball_subset_closedBall hz,hp⟩
  apply (ha k (mem_ball_self hρ)).congr
  filter_upwards [closedBall_mem_nhds k hρ] with z hz
  simp only [F, if_pos hz]
  change (∫ p in Icc l r ×ˢ cube, integrand G z p ∂volume.prod volume) = _
  rw [setIntegral_prod _ (hi z hz), intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]
  simp only [integrand, integrate, integral_mul_const]

open WeakParts

/-- The weak form on the full positive axis for Re k > 0.
Tests can straddle either or both critical radii. -/
theorem weak_positive (hlr : l ≤ r) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hl : φ =ᶠ[𝓝 l] 0) (hr : φ =ᶠ[𝓝 r] 0) (hk : 0 < k.re) :
    (∫ t in l..r, Haar.moment t k * adjoint φ k t) = 0 := by
  let U : Set ℂ := {z | 0 < z.re}
  let Q : ℂ → ℂ := fun z => ∫ t in l..r, integrate (weight z) t * adjoint φ z t
  have ha : AnalyticOnNhd ℂ Q U := fun _ hz =>
    weak_analytic hlr (adjoint_continuous hφ) (adjoint_diff hφ) hz
  have ht : Q =ᶠ[𝓝 4] (fun _ => 0) := by
    have hz : ∀ᶠ z in 𝓝 (4 : ℂ), 3 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hz] with z hz
    exact weak_adjoint z hlr (weight_integral_contDiff hz) hφ hl hr (fun t _ => ode z hz t)
  have hU : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have eq : Q k = 0 := ha.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hU (show (4:ℂ) ∈ U by change 0 < (4:ℂ).re; norm_num) ht hk
  simp_rw [Haar.moment_eq_weight, mul_assoc]
  unfold Q at eq
  rw [intervalIntegral.integral_const_mul, eq, mul_zero]

/-- The entire exterior branch, with arbitrary complex k. -/
theorem exterior (k : ℂ) {t : ℝ} (ht : t < 0) : residual k t = 0 :=
  normalize k t (Exterior.equation ode k ht)

/-- At every parameter the punctured germ of any meromorphic continuation
of the actual paired residual vanishes. The equality on the initial domain
is just the identification of the extension, not an ODE hypothesis. -/
theorem weak_germ (hlr : l ≤ r) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hl : φ =ᶠ[𝓝 l] 0) (hr : φ =ᶠ[𝓝 r] 0)
    {H : ℂ → ℂ} (hm : Meromorphic H)
    (he : ∀ z : ℂ, 0 < z.re → H z = ∫ t in l..r, Haar.moment t z * adjoint φ z t)
    (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, H z = 0 := by
  apply Laurent.continueFromHalfPlane hm _ a
  intro z hz
  have h : 0 < z.re := by linarith
  exact (he z h).trans (weak_positive hlr hφ hl hr h)

end Cue.Equation
