import Cue.MellinGamma
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The outer integral in the two-variable Mellin calculation

Section 4.3 uses the change of variables ξ = q/ρ in the common part
of two Taylor expansions. These lemmas evaluate a monomial there and
estimate the integrated double remainder uniformly, including Re d = 0.
-/

noncomputable section
namespace Cue.Outer

open Complex MeasureTheory Set

private theorem nonzero_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (0 : ℝ) ∉ uIcc a b := by
  rw [uIcc_of_le hab]
  exact fun h => ha.not_ge h.1

private theorem monomial_point {ρ : ℝ} (hρ : 0 < ρ)
    (q : ℝ) (d : ℂ) (i j : ℕ) :
    (ρ : ℂ) ^ (d - 1) * (ρ : ℂ) ^ i * ((q : ℂ) / ρ) ^ j =
      (ρ : ℂ) ^ (d + i - j - 1) * (q : ℂ) ^ j := by
  have h : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  rw [show d + i - j - 1 = d - 1 + i - j by ring, cpow_sub (d - 1 + i) j h,
    cpow_add _ _ h, cpow_natCast, cpow_natCast, div_pow]
  ring

/-- Both exponents in the overlap of the two Taylor polynomials. -/
theorem monomial {C q δ : ℝ} (hC : 0 < C) (hq : 0 < q) (hδ : C * q ≤ δ)
    (d : ℂ) (i j : ℕ) (hd : d + i - j ≠ 0) :
    (∫ ρ : ℝ in C * q..δ, (ρ : ℂ) ^ (d - 1) * (ρ : ℂ) ^ i * ((q : ℂ) / ρ) ^ j) =
      ((δ : ℂ) ^ (d + i - j) * (q : ℂ) ^ j -
        (C : ℂ) ^ (d + i - j) * (q : ℂ) ^ (d + i)) / (d + i - j) := by
  have hpos := mul_pos hC hq
  have heq : EqOn
      (fun ρ : ℝ => (ρ : ℂ) ^ (d - 1) * (ρ : ℂ) ^ i * ((q : ℂ) / ρ) ^ j)
      (fun ρ => (ρ : ℂ) ^ (d + i - j - 1) * (q : ℂ) ^ j) (uIcc (C*q) δ) := by
    rw [uIcc_of_le hδ]
    intro ρ hρ
    exact monomial_point (hpos.trans_le hρ.1) q d i j
  have hne : d + i - j - 1 ≠ -1 := by
    intro h
    apply hd
    linear_combination h
  have hcomb : (q : ℂ) ^ (d + i - j) * (q : ℂ) ^ j = (q : ℂ) ^ (d + i) := by
    rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr hq.ne'), sub_add_cancel]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const,
    integral_cpow (.inr ⟨hne, nonzero_interval hpos hδ⟩), sub_add_cancel,
    ofReal_mul, mul_cpow_ofReal_nonneg hC.le hq.le, div_mul_eq_mul_div, sub_mul,
    mul_assoc, hcomb]

private theorem power_control {q ρ : ℝ} (hq : 0 < q) (hρ : q ≤ ρ) (h₁ : ρ ≤ 1)
    (x : ℝ) : ρ ^ x ≤ q ^ min 0 x := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, Real.rpow_zero]
    exact Real.rpow_le_one (hq.le.trans hρ) h₁ hx
  · rw [min_eq_right hx]
    exact Real.rpow_le_rpow_of_nonpos hq hρ hx

/-- Uniform remainder estimate when the remainder has the bound M ρ^N ξ^N
throughout the rectangle. Only continuity along the hyperbola is needed. -/
theorem remainder {C q δ M : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hδ : C * q ≤ δ)
    (h₁ : δ ≤ 1) (hM : 0 ≤ M) (d : ℂ) (N : ℕ) (G : ℝ → ℝ → ℂ)
    (hc : ContinuousOn (fun ρ => G ρ (q / ρ)) (Icc (C * q) δ))
    (hG : ∀ ρ ∈ Icc 0 δ, ∀ ξ ∈ Icc 0 (1 / C), ‖G ρ ξ‖ ≤ M * ρ^N * ξ^N) :
    IntervalIntegrable (fun ρ : ℝ => (ρ : ℂ) ^ (d - 1) * G ρ (q / ρ)) volume (C*q) δ ∧
    ‖∫ ρ : ℝ in C*q..δ, (ρ : ℂ) ^ (d - 1) * G ρ (q / ρ)‖ ≤
      M * q ^ ((N : ℝ) + min 0 d.re) * |Real.log q| := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hqC : q ≤ C * q := le_mul_of_one_le_left hq.le hC
  have hpos := hq.trans_le hqC
  have hδp := hpos.trans_le hδ
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ]
    refine ContinuousOn.mul (continuousOn_of_forall_continuousAt ?_) hc
    intro ρ hρ
    exact continuousAt_ofReal_cpow_const ρ (d-1) (.inr (hpos.trans_le hρ.1).ne')
  let B := M * q ^ ((N : ℝ) + min 0 d.re)
  have hB : 0 ≤ B := mul_nonneg hM (Real.rpow_nonneg hq.le _)
  have hbound : IntervalIntegrable (fun ρ : ℝ => B * ρ⁻¹) volume (C*q) δ := by
    apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ]
    exact continuousOn_of_forall_continuousAt fun ρ hρ =>
      continuousAt_inv₀ (hpos.trans_le hρ.1).ne'
  refine (intervalIntegral.norm_integral_le_of_norm_le hδ ?_ hbound).trans ?_
  · refine Filter.Eventually.of_forall fun ρ hρ => ?_
    have hρp := hpos.trans hρ.1
    have hξ : q / ρ ∈ Icc 0 (1 / C) := by
      refine ⟨(div_pos hq hρp).le, (div_le_div_iff₀ hρp hCp).mpr ?_⟩
      rw [one_mul, mul_comm]
      exact hρ.1.le
    have herr : ‖G ρ (q / ρ)‖ ≤ M * q^N := by
      have h := hG ρ ⟨hρp.le, hρ.2⟩ _ hξ
      rwa [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρp.ne'] at h
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hρp, sub_re, one_re,
      Real.rpow_sub_one hρp.ne', div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (power_control hq (hqC.trans hρ.1.le) (hρ.2.trans h₁) d.re)
      (inv_nonneg.mpr hρp.le)) herr (norm_nonneg _) ?_).trans_eq ?_
    · exact mul_nonneg (Real.rpow_nonneg hq.le _) (inv_nonneg.mpr hρp.le)
    · dsimp only [B]
      rw [Real.rpow_add hq, Real.rpow_natCast]
      ring
  · rw [intervalIntegral.integral_const_mul, integral_inv (nonzero_interval hpos hδ),
      Real.log_div hδp.ne' hpos.ne']
    apply mul_le_mul_of_nonneg_left _ hB
    have hlog := Real.log_le_log hq hqC
    have hneg := Real.log_nonpos hδp.le h₁
    linarith [neg_le_abs (Real.log q)]

open Filter Metric
open scoped Topology

/-- Local holomorphy under the integral sign. Domination of the integrand
already controls its derivative on smaller disks by the Cauchy estimate. -/
theorem analytic_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → X → ℂ} {g : X → ℝ}
    (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hg : Integrable g μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) U)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖F z x‖ ≤ g x) :
    AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hr' := half_pos hr
  have hinc : ∀ w ∈ ball z (r/2), closedBall w (r/2) ⊆ U := by
    intro w hw
    exact (closedBall_subset_ball' (by linarith [mem_ball.mp hw] :
      r/2 + dist w z < r)).trans hsub
  let F' (w : ℂ) (x : X) := deriv (fun y => F y x) w
  have hm' : AEStronglyMeasurable (F' z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun w x => slope (fun y => F y x) z w)
    · intro w
      simp only [slope_def_field, div_eq_inv_mul]
      exact ((hm w).sub (hm z)).const_mul _
    · filter_upwards [hd] with x hx
      exact hasDerivAt_iff_tendsto_slope.mp
        (hx.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ ball z (r/2), ‖F' w x‖ ≤ g x / (r/2) := by
    filter_upwards [hd, hb] with x hx hbx w hw
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      (hx.diffContOnCl_ball (hinc w hw)) fun y hy =>
        hbx _ (hinc w hw (sphere_subset_closedBall hy))
  have hi := hg.mono' (hm z) (hb.mono fun x hx => hx z hz)
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ ball z (r/2),
      HasDerivAt (fun y => F y x) (F' w x) w := by
    filter_upwards [hd] with x hx w hw
    exact (hx.differentiableAt
      (hU.mem_nhds (hinc w hw (mem_closedBall_self hr'.le)))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hr') (Eventually.of_forall hm) hi hm' hbound
    (hg.div_const (r / 2)) hdiff).2.differentiableAt.differentiableWithinAt

/-- The weight of the outer remainder after putting q = av. The application
has α = 4k + 8 + w and d = w + 2k + 1. -/
def weighted (α : ℂ) (a v : ℝ) (R : ℂ) : ℂ :=
  (a : ℂ) ^ α * (Real.sqrt (v * (2 - v)) : ℂ) * R

/-- A single bound on the entire corner, independent of the parameter,
once N is chosen large enough for the two indicated inequalities.
One power absorbs the logarithm, even on the line Re d = 0. -/
theorem corner_bound {N : ℕ} {M a v : ℝ} {α d R : ℂ}
    (hM : 0 ≤ M) (ha : 0 < a) (ha' : a ≤ 1) (hv : 0 < v) (hv' : v ≤ 2) (hq : a*v ≤ 1)
    (hN : 1 ≤ (N : ℝ) + min 0 d.re)
    (hα : 1 ≤ α.re + ((N : ℝ) + min 0 d.re))
    (hR : ‖R‖ ≤ M * (a * v) ^ ((N : ℝ) + min 0 d.re) * |Real.log (a * v)|) :
    ‖weighted α a v R‖ ≤ M * 2 ^ N := by
  let t := (N : ℝ) + min 0 d.re
  have hq' := mul_pos ha hv
  have hlog : |Real.log (a * v)| ≤ (a * v)⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hq'.le hq), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hq')).trans (by linarith)
  have herr : ‖R‖ ≤ M * (a ^ (t-1) * v ^ (t-1)) := by
    refine hR.trans ((mul_le_mul_of_nonneg_left hlog
      (mul_nonneg hM (Real.rpow_nonneg hq'.le t))).trans_eq ?_)
    rw [← Real.mul_rpow ha.le hv.le, Real.rpow_sub_one hq'.ne', div_eq_mul_inv, mul_assoc]
  have hvpow : v ^ (t-1) ≤ 2 ^ N := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hv.le hv' (sub_nonneg.mpr hN)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        linarith [min_le_left (0 : ℝ) d.re]))
  have hapow : a ^ (α.re + (t-1)) ≤ 1 :=
    Real.rpow_le_one ha.le ha' (by dsimp [t]; linarith)
  have hroot : Real.sqrt (v * (2 - v)) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (v-1)])
  rw [weighted, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ha,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ a ^ α.re * 1 * (M * (a ^ (t-1) * v ^ (t-1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg ha.le _)) herr
        (norm_nonneg _) (by positivity)
    _ = M * (a ^ (α.re + (t-1)) * v ^ (t-1)) := by rw [Real.rpow_add ha]; ring
    _ ≤ M * 2^N := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.rpow_nonneg hv.le _) hapow).trans hvpow) hM

/-- The rectangle in the two remaining variables; endpoints are null sets. -/
def corner (A : ℝ) := Ioo (0 : ℝ) A ×ˢ Ioo (0 : ℝ) 2

theorem corner_analytic {A M : ℝ} {N : ℕ} {U : Set ℂ}
    {α d : ℂ → ℂ} {R : ℂ → ℝ × ℝ → ℂ}
    (hA : 2*A ≤ 1) (hM : 0 ≤ M) (hU : IsOpen U)
    (hα : DifferentiableOn ℂ α U)
    (hN : ∀ z ∈ U, 1 ≤ (N : ℝ) + min 0 (d z).re ∧
      1 ≤ (α z).re + ((N : ℝ) + min 0 (d z).re))
    (hm : ∀ z, Measurable (R z))
    (hd : ∀ x ∈ corner A, DifferentiableOn ℂ (fun z => R z x) U)
    (hb : ∀ x ∈ corner A, ∀ z ∈ U, ‖R z x‖ ≤
      M * (x.1 * x.2) ^ ((N : ℝ) + min 0 (d z).re) * |Real.log (x.1 * x.2)|) :
    AnalyticOnNhd ℂ (fun z => ∫ x in corner A,
      weighted (α z) x.1 x.2 (R z x)) U := by
  have hfin : IntegrableOn (fun _ => M * 2^N) (corner A) := by
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hmem : ∀ᵐ x ∂volume.restrict (corner A), x ∈ corner A :=
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  apply analytic_integral hU _ hfin
  · filter_upwards [hmem] with x hx
    have hp : (x.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.1.ne'
    exact ((hα.const_cpow (.inl hp)).mul (differentiableOn_const _)).mul (hd x hx)
  · filter_upwards [hmem] with x hx z hz
    have ha := hx.1.1
    have hq : x.1 * x.2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx.2.2.le ha.le).trans (by linarith [hx.1.2])
    exact corner_bound hM ha (by linarith [hx.1.2]) hx.2.1 hx.2.2.le hq
      (hN z hz).1 (hN z hz).2 (hb x hx z hz)
  · intro z
    apply Measurable.aestronglyMeasurable
    unfold weighted
    have := hm z
    fun_prop

/-- The double remainder on the hyperbola q = av. -/
def outerIntegral (C δ : ℝ) (d : ℂ) (G : ℝ × ℝ → ℝ → ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∫ ρ in Ioc (C * (x.1 * x.2)) δ, (ρ : ℂ) ^ (d - 1) * G x ρ (x.1 * x.2 / ρ)

private theorem measurable_outer {C δ : ℝ} {d : ℂ} {G : ℝ × ℝ → ℝ → ℝ → ℂ}
    (hm : Measurable (fun y : (ℝ × ℝ) × ℝ => G y.1 y.2 (y.1.1 * y.1.2 / y.2))) :
    Measurable (outerIntegral C δ d G) := by
  let f (x : ℝ × ℝ) (ρ : ℝ) := (ρ : ℂ) ^ (d-1) * G x ρ (x.1*x.2 / ρ)
  let H (x : ℝ × ℝ) := (Ioc (C * (x.1 * x.2)) δ).indicator (f x)
  have hs : MeasurableSet {y : (ℝ × ℝ) × ℝ | y.2 ∈ Ioc (C * (y.1.1 * y.1.2)) δ} :=
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hh : Measurable (Function.uncurry H) := by
    exact (Measurable.mul (show Measurable (fun y : (ℝ × ℝ) × ℝ =>
      (y.2 : ℂ) ^ (d - 1)) by fun_prop) hm).indicator hs
  have he : outerIntegral C δ d G = fun x => ∫ ρ, H x ρ := by
    funext x
    dsimp only [H, f, outerIntegral]
    rw [integral_indicator measurableSet_Ioc]
  rw [he]
  exact (StronglyMeasurable.integral_prod_right (f := H) hh.stronglyMeasurable).measurable

private theorem outer_analytic {C δ q M : ℝ} {N : ℕ} {U : Set ℂ} {d : ℂ → ℂ}
    {G : ℂ → ℝ → ℝ → ℂ} (hC : 1 ≤ C) (hq : 0 < q) (hδ : δ ≤ 1)
    (hM : 0 ≤ M) (hU : IsOpen U) (hd : DifferentiableOn ℂ d U)
    (hN : ∀ z ∈ U, 1 ≤ (N : ℝ) + min 0 (d z).re)
    (hm : ∀ z, Measurable (fun ρ => G z ρ (q / ρ)))
    (hg : ∀ ρ ∈ Ioc (C*q) δ, DifferentiableOn ℂ (fun z => G z ρ (q/ρ)) U)
    (hb : ∀ z ∈ U, ∀ ρ ∈ Icc 0 δ, ∀ ξ ∈ Icc 0 (1 / C), ‖G z ρ ξ‖ ≤ M * ρ^N * ξ^N) :
    DifferentiableOn ℂ (fun z => ∫ ρ in Ioc (C*q) δ,
      (ρ : ℂ) ^ (d z - 1) * G z ρ (q/ρ)) U := by
  have hfin : IntegrableOn (fun _ => M) (Ioc (C*q) δ) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Ioc_subset_Icc_self
  have hmem : ∀ᵐ ρ ∂volume.restrict (Ioc (C*q) δ), ρ ∈ Ioc (C*q) δ :=
    ae_restrict_mem measurableSet_Ioc
  have hCp := zero_lt_one.trans_le hC
  apply AnalyticOnNhd.differentiableOn
  apply analytic_integral hU _ hfin
  · filter_upwards [hmem] with ρ hρ
    have hp : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ((mul_pos hCp hq).trans hρ.1).ne'
    exact ((hd.sub (differentiableOn_const _)).const_cpow (.inl hp)).mul (hg ρ hρ)
  · filter_upwards [hmem] with ρ hρ z hz
    have hp := (mul_pos hCp hq).trans hρ.1
    have hξ : q/ρ ∈ Icc 0 (1/C) := by
      refine ⟨(div_pos hq hp).le, (div_le_div_iff₀ hp hCp).mpr ?_⟩
      rw [one_mul, mul_comm]
      exact hρ.1.le
    have h₁ : q/ρ ≤ 1 := hξ.2.trans (one_div_le_one_div_of_le zero_lt_one hC |>.trans_eq
      (by simp))
    have hle : -(N : ℝ) ≤ (d z).re - 1 := by
      linarith [(hN z hz), min_le_right (0 : ℝ) (d z).re]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp, sub_re, one_re]
    refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hp (hρ.2.trans hδ) hle)
      (hb z hz ρ ⟨hp.le, hρ.2⟩ _ hξ) (norm_nonneg _) (Real.rpow_nonneg hp.le _)).trans ?_
    rw [Real.rpow_neg hp.le, Real.rpow_natCast]
    calc
      _ = M * (q/ρ)^N := by field_simp
      _ ≤ M := mul_le_of_le_one_right hM (pow_le_one₀ hξ.1 h₁)
  · intro z
    exact (Measurable.mul (by fun_prop) (hm z)).aestronglyMeasurable

open Cue.Cone (radial d)

/-- A single truncation order suffices uniformly on any fixed disk,
even if Re d changes sign in the disk. -/
theorem truncation_order (k w₀ : ℂ) (r : ℝ) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N → ∀ z ∈ ball w₀ r,
      1 ≤ (N : ℝ) + min 0 (d z k).re ∧
      1 ≤ (radial z k).re + ((N : ℝ) + min 0 (d z k).re) := by
  let b := min 0 ((d w₀ k).re - r)
  obtain ⟨L, hL⟩ := exists_nat_gt (max (1 - b) (1 - b - ((radial w₀ k).re - r)))
  refine ⟨L, ?_⟩
  intro N hN z hz
  have h' : max (1 - b) (1 - b - ((radial w₀ k).re - r)) < (N : ℝ) :=
    hL.trans_le (by exact_mod_cast hN)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h'
  have hlow : w₀.re - z.re < r := by
    rw [← sub_re]
    exact (Complex.re_le_norm _).trans_lt
      (by rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hz)
  have hd : b ≤ min 0 (d z k).re := by
    refine min_le_min_left _ ?_
    simp only [d, add_re]
    linarith
  have ha : (radial w₀ k).re - r ≤ (radial z k).re := by
    simp only [radial, add_re]
    linarith
  constructor <;> linarith

/-- Holomorphy of the actual integrated product remainder in the cone
chart. The amplitude G can depend on w, a, v, ρ and ξ. For the local
application it is the double Taylor remainder, with the stated product
bound before integrating in ρ. No bound or regularity of an integrated
coefficient is assumed. -/
theorem double_remainder {A C δ M : ℝ} {N : ℕ} {U : Set ℂ} (k : ℂ)
    {G : ℂ → ℝ × ℝ → ℝ → ℝ → ℂ}
    (hC : 1 ≤ C) (hA : C * (2*A) ≤ δ) (hδ : δ ≤ 1) (hM : 0 ≤ M) (hU : IsOpen U)
    (hN : ∀ z ∈ U, 1 ≤ (N : ℝ) + min 0 (d z k).re ∧
      1 ≤ (radial z k).re + ((N : ℝ) + min 0 (d z k).re))
    (hm : ∀ z, Measurable
      (fun y : (ℝ × ℝ) × ℝ => G z y.1 y.2 (y.1.1 * y.1.2 / y.2)))
    (hc : ∀ x ∈ corner A, ∀ z ∈ U, ContinuousOn (fun ρ => G z x ρ (x.1*x.2/ρ))
      (Icc (C * (x.1*x.2)) δ))
    (hd : ∀ x ∈ corner A, ∀ ρ ∈ Ioc (C * (x.1*x.2)) δ,
      DifferentiableOn ℂ (fun z => G z x ρ (x.1*x.2/ρ)) U)
    (hb : ∀ x ∈ corner A, ∀ z ∈ U, ∀ ρ ∈ Icc 0 δ, ∀ ξ ∈ Icc 0 (1 / C),
      ‖G z x ρ ξ‖ ≤ M * ρ^N * ξ^N) :
    AnalyticOnNhd ℂ (fun z => ∫ x in corner A,
      weighted (radial z k) x.1 x.2 (outerIntegral C δ (d z k) (G z) x)) U := by
  have hA' : 2*A ≤ 1 := by
    by_cases h : 0 ≤ 2*A
    · exact (le_mul_of_one_le_left h hC).trans (hA.trans hδ)
    · linarith
  have hα : DifferentiableOn ℂ (fun z => radial z k) U := by unfold radial; fun_prop
  have hd' : DifferentiableOn ℂ (fun z => d z k) U := by unfold d; fun_prop
  apply corner_analytic (d := fun z => d z k) hA' hM hU hα hN
    (fun z => measurable_outer (hm z))
  · intro x hx
    have hm' (z : ℂ) : Measurable (fun ρ => G z x ρ (x.1*x.2/ρ)) :=
      (hm z).comp (show Measurable (fun ρ => (x, ρ)) by fun_prop)
    exact outer_analytic hC (mul_pos hx.1.1 hx.2.1) hδ hM hU hd'
      (fun z hz => (hN z hz).1) hm' (hd x hx) (hb x hx)
  · intro x hx z hz
    have hq : C * (x.1*x.2) ≤ δ := by
      refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)).trans hA
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul hx.1.2.le hx.2.2.le hx.2.1.le (hx.1.1.trans hx.1.2).le
    rw [outerIntegral, ← intervalIntegral.integral_of_le hq]
    exact (remainder hC (mul_pos hx.1.1 hx.2.1) hq hδ hM (d z k) N (G z x)
      (hc x hx z hz) (hb x hx z hz)).2

end Cue.Outer
