import Cue.TorusIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Holomorphy of the parameter-dependent Weyl integral. We allow
an integrable weight, so that one lower absolute moment suffices.
No differentiability of the weight is needed. Cauchy estimates on a
slightly larger disk provide a single integrable majorant.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate
namespace Cue.Haar

section Powers
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [OpensMeasurableSpace X] {μ : Measure X}
  {K : Set X} {P : X → ℝ} {W : X → ℂ} {k : ℂ}

def powerIntegral (μ : Measure X) (K : Set X) (P : X → ℝ) (W : X → ℂ) (k : ℂ) :=
  ∫ x in K, (P x : ℂ) ^ k * W x ∂μ

private theorem power_diff (hK : IsCompact K) (hp : Continuous P)
    (hw : IntegrableOn W K μ) (hk : 0 < k.re ∨ ∀ x ∈ K, P x ≠ 0) :
    DifferentiableAt ℂ (powerIntegral μ K P W) k := by
  let U : Set ℂ := {z | 0 < z.re ∨ ∀ x ∈ K, P x ≠ 0}
  have hu : IsOpen U := by
    by_cases H : ∀ x ∈ K, P x ≠ 0
    · rw [show U = univ from Set.eq_univ_of_forall (fun _ => Or.inr H)]
      exact isOpen_univ
    · simp only [U, H, or_false]
      exact isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (show k ∈ U from hk))
  have hr' : 0 < r/2 := half_pos hr
  let F (z : ℂ) (x : X) := (P x : ℂ)^z
  let D (z : ℂ) (x : X) := F z x * Complex.log (P x)
  have hF : ContinuousOn (fun q : ℂ × X => F q.1 q.2) (closedBall k r ×ˢ K) := by
    intro q hq
    have hc : 0 < q.1.re ∨ P q.2 ≠ 0 := (hrU hq.1).imp_right fun h => h _ hq.2
    exact ((Complex.continuousAt_ofReal_cpow _ _ hc).comp
      (f := fun q : ℂ × X => (P q.2, q.1))
      (((hp.comp continuous_snd).prodMk continuous_fst).continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k r).prod hK).exists_bound_of_continuousOn hF
  have hm (z : ℂ) (hz : z ∈ closedBall k r) :
      AEStronglyMeasurable (F z) (μ.restrict K) :=
    (hF.comp (f := fun x => (z,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hz,hx⟩)).aestronglyMeasurable hK.measurableSet
  have hD (x : X) (hx : x ∈ K) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun w => F w x) (D z x) z := by
    have hn : (P x : ℂ) ≠ 0 ∨ z ≠ 0 := by
      rcases hz with h|h
      · exact .inr (fun h' => by simp [h'] at h)
      · exact .inl (Complex.ofReal_ne_zero.mpr (h x hx))
    simpa only [D, F, mul_one] using (hasDerivAt_id' z).const_cpow hn
  have h0 := mem_closedBall_self hr.le (x := k)
  have hm0 := hm k h0
  have hi : Integrable (fun x => F k x * W x) (μ.restrict K) :=
    hw.bdd_mul hm0 ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC (k,x) ⟨h0,hx⟩)
  have hdmeas : AEStronglyMeasurable (fun x => D k x * W x) (μ.restrict K) :=
    (hm0.mul (Complex.measurable_log.comp
      (Complex.continuous_ofReal.comp hp).measurable).aestronglyMeasurable).mul hw.aestronglyMeasurable
  have hd : ∀ᵐ x ∂μ.restrict K, ∀ z ∈ ball k (r/2), ‖D z x * W x‖ ≤ C/(r/2) * ‖W x‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro z hz
    have sub : closedBall z (r/2) ⊆ closedBall k r :=
      closedBall_subset_closedBall' (by have ht := mem_ball.mp hz; linarith)
    have hdiff : DifferentiableOn ℂ (fun w => F w x) U :=
      fun y hy => (hD x hx y hy).differentiableAt.differentiableWithinAt
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← (hD x hx z (hrU (sub (mem_closedBall_self hr'.le)))).deriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      (hdiff.diffContOnCl_ball (sub.trans hrU))
      (fun y hy => hC (y,x) ⟨sub (sphere_subset_closedBall hy), hx⟩)
  apply HasDerivAt.differentiableAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => F z x * W x) (F' := fun z x => D z x * W x)
    (ball_mem_nhds k hr') ?_ hi hdmeas hd (hw.norm.const_mul _) ?_).2
  · filter_upwards [closedBall_mem_nhds k hr] with z hz
    exact (hm z hz).mul hw.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro z hz
    exact (hD x hx z (hrU (ball_subset_closedBall (ball_subset_ball (by linarith : r/2 ≤ r) hz)))).mul_const _

theorem analytic_power (hK : IsCompact K) (hp : Continuous P) (hw : IntegrableOn W K μ)
    (hk : 0 < k.re ∨ ∀ x ∈ K, P x ≠ 0) : AnalyticAt ℂ (powerIntegral μ K P W) k := by
  rcases hk with hk|hk
  · exact DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      (fun z hz => (power_diff hK hp hw (.inl hz)).differentiableWithinAt)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk)
  · exact Differentiable.analyticAt (fun _ => power_diff hK hp hw (.inr hk)) k


/-- To extend holomorphy to the left it suffices to establish one
lower moment. No hypotheses about logarithmic factors or differentiability
of the pairing are used. -/
theorem analytic_above (hK : IsCompact K) (hp : Continuous P)
    (hz : ∀ᵐ x ∂μ.restrict K, P x ≠ 0 ∨ W x = 0)
    (b : ℝ) (hb : IntegrableOn (fun x => (P x : ℂ) ^ (b:ℂ) * W x) K μ)
    (hk : b < k.re) : AnalyticAt ℂ (powerIntegral μ K P W) k := by
  have he : powerIntegral μ K P W = fun z =>
      powerIntegral μ K P (fun x => (P x : ℂ) ^ (b:ℂ) * W x) (z-b) := by
    funext z
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rcases hx with hn|hw
    · rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn), sub_add_cancel]
    · simp [hw]
  rw [he]
  exact (analytic_power (k := k-b) hK hp hb
    (Or.inl (by rw [Complex.sub_re, Complex.ofReal_re]; linarith))).comp
    (f := fun z : ℂ => z-(b:ℂ)) (analyticAt_id.sub analyticAt_const)

end Powers

open ZeroLocus Torus

/-- Normalized exterior-coordinate moment F_k(u), t = log u.
It is defined by the Weyl angular integral, on either side. -/
def moment (t : ℝ) (k : ℂ) :=
  (9 : ℂ)^(-k) / (6 * (2 * (Real.pi:ℂ))^3) *
    powerIntegral volume cube (fun a => ‖A (t,a)‖^2)
      (fun a => ((‖Δ (0,a)‖^2 : ℝ) : ℂ)) k

theorem moment_eq_weight (t : ℝ) (k : ℂ) :
    moment t k = -((9 : ℂ)^(-k) / (6 * (2 * (Real.pi:ℂ))^3)) *
      integrate (weight k) t := by
  unfold moment powerIntegral integrate
  rw [neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  simp only [weight, delta_sign, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ring

private theorem cont_A : Continuous A := (smooth_A (n := 0)).continuous
private theorem cont_Δ : Continuous Δ := (smooth_Δ (n := 0)).continuous

theorem moment_analytic {t : ℝ} {k : ℂ} (h : 0 < k.re ∨ t < 0) :
    AnalyticAt ℂ (moment t) k := by
  have hp : Continuous (fun a : Angles => ‖A (t,a)‖^2) :=
    (cont_A.comp (continuous_const.prodMk continuous_id)).norm.pow _
  have hw : Continuous (fun a : Angles => ((‖Δ (0,a)‖^2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((cont_Δ.comp (continuous_const.prodMk continuous_id)).norm.pow _)
  have hq : Differentiable ℂ (fun z : ℂ => (9 : ℂ)^(-z) / (6 * (2 * (Real.pi:ℂ))^3)) :=
    fun z => ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num :
      (9 : ℂ) ≠ 0))).div_const _
  exact (hq.analyticAt _).mul (analytic_power cube_compact hp
    (hw.continuousOn.integrableOn_compact cube_compact)
    (h.imp_right fun ht a _ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (A_ne ht))))

theorem exterior_entire {t : ℝ} (ht : t < 0) : Differentiable ℂ (moment t) :=
  fun _ => (moment_analytic (.inr ht)).differentiableAt

theorem moment_six {k : ℂ} (hk : 3 < k.re) :
    ContDiff ℝ 6 (fun t => moment t k) := by
  simp_rw [moment_eq_weight]
  exact contDiff_const.mul (weight_integral_contDiff hk)

/-- Weak Weyl integral on a bounded log-radius interval, using
s = exp(-t) and ds = -s dt. The interval may cross both critical radii. -/
def weak (a b : ℝ) (φ : ℝ → ℂ) :=
  powerIntegral volume (Icc a b ×ˢ cube)
    (fun p : Point => ‖A p‖^2 * Real.exp (-2*p.1))
    (fun p => φ (Real.exp (-p.1)) * (Real.exp (-p.1) : ℂ) *
      ((‖Δ (0,p.2)‖^2 : ℝ) : ℂ) / (6 * (2 * (Real.pi:ℂ))^3))

theorem weak_analytic (a b : ℝ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {k : ℂ} (h : 0 < k.re ∨ b < 0) : AnalyticAt ℂ (weak a b φ) k := by
  have hp : Continuous (fun p : Point => ‖A p‖^2 * Real.exp (-2*p.1)) :=
    (cont_A.norm.pow _).mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have hΔ : Continuous (fun p : Point => Δ (0,p.2)) :=
    cont_Δ.comp (continuous_const.prodMk continuous_snd)
  have hc := (isCompact_Icc (a := a) (b := b)).prod cube_compact
  apply analytic_power hc hp
  · apply ContinuousOn.integrableOn_compact hc
    apply Continuous.continuousOn
    fun_prop
  · exact h.imp_right fun hb p hp' =>
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (A_ne (lt_of_le_of_lt hp'.1.2 hb))))
        (Real.exp_pos _).ne'

end Cue.Haar
