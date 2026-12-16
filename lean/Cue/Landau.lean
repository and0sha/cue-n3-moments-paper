import Cue.Haar
import Mathlib.Analysis.Analytic.OfScalars

/-!
A positivity argument for a Laplace integral. Agreement on a unit disk
and holomorphy on the disk of radius two force absolute convergence
at every real 0 ≤ t < 2. Positivity is used twice, first to majorize
the Taylor series and then to recover integrability from its sum.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology
namespace Cue.Landau

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {W X : α → ℝ}

private theorem extend {F : ℂ → ℂ} {m : ℕ → ℝ} {C : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 2))
    (hC : ∀ n, ‖m n‖ ≤ C)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (m n : ℂ) * z^n) (F z))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 2) :
    Summable (fun n => m n * t^n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (m n : ℂ))
  have hp : HasFPowerSeriesOnBall F p 0 1 := by
    constructor
    · simpa using p.le_radius_of_bound C (r := 1) (fun n => by
        simpa [p, FormalMultilinearSeries.ofScalars_norm] using hC n)
    · exact zero_lt_one
    · intro z hz
      have hr : ‖z‖ < 1 := by
        rw [mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at hz
        exact hz
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using hs z hr
  obtain ⟨r,htr,hr⟩ := exists_between ht'
  let R : ℝ≥0 := ⟨r, ht.trans htr.le⟩
  have hc := (hF.mono (closedBall_subset_ball hr)).hasFPowerSeriesOnBall
    (R := R) (show 0 < R from ht.trans_lt htr)
  have he := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  rw [← he] at hc
  have hmem : (t:ℂ) ∈ eball (0 : ℂ) (R:ℝ≥0∞) := by
    rw [mem_eball,edist_dist,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ht,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htr) |>.mpr htr
  simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul,Complex.ofReal_re] using
      (Complex.hasSum_re (hc.hasSum hmem)).summable

theorem positive {F : ℂ → ℂ} (hW : Measurable W) (hX : Measurable X)
    (hw : ∀ᵐ x ∂μ, 0 ≤ W x) (hx : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hi : Integrable (fun x => W x * Real.exp (X x)) μ)
    (hF : DifferentiableOn ℂ F (ball 0 2))
    (he : ∀ z : ℂ, ‖z‖ < 1 → F z = ∫ x, (W x : ℂ) * Complex.exp (z * X x) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 2) :
    Integrable (fun x => W x * Real.exp (t * X x)) μ := by
  let c (n : ℕ) (x : α) := W x * (X x ^ n / (n.factorial : ℝ))
  let m (n : ℕ) := ∫ x, c n x ∂μ
  have hp : ∀ᵐ x ∂μ, ∀ n, 0 ≤ c n x := by
    filter_upwards [hw,hx] with x h1 h2
    intro n
    unfold c
    positivity
  have hs (x : α) (u : ℝ) :
      HasSum (fun n => c n x * u^n) (W x * Real.exp (u * X x)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert (NormedSpace.expSeries_div_hasSum_exp (u * X x)).mul_left (W x) using 1
    funext n
    simp only [c,mul_pow]
    ring
  have h1 (x : α) : HasSum (fun n => c n x) (W x * Real.exp (X x)) := by
    simpa using hs x 1
  have hle (n : ℕ) : ∀ᵐ x ∂μ, ‖c n x‖ ≤ W x * Real.exp (X x) := by
    filter_upwards [hp] with x h
    rw [Real.norm_of_nonneg (h n), ← (h1 x).tsum_eq]
    exact (h1 x).summable.le_tsum n (fun i _ => h i)
  have hm (n : ℕ) : Measurable (c n) := by unfold c; fun_prop
  have hc (n : ℕ) : Integrable (c n) μ := hi.mono' (hm n).aestronglyMeasurable (hle n)
  have hn (n : ℕ) : 0 ≤ m n := integral_nonneg_of_ae (hp.mono fun _ h => h n)
  have hb (n : ℕ) : ‖m n‖ ≤ ∫ x, W x * Real.exp (X x) ∂μ :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae (hc n).norm hi (hle n))
  have hsum : Summable (fun n => m n * t^n) := by
    refine extend hF hb ?_ ht ht'
    intro z hz
    rw [he z hz]
    simp_rw [m, ← integral_complex_ofReal, ← integral_mul_const]
    apply hasSum_integral_of_dominated_convergence c
    · intro n
      exact ((hm n).complex_ofReal.mul_const _).aestronglyMeasurable
    · intro n
      filter_upwards [hp] with x h
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h n),norm_pow]
      exact mul_le_of_le_one_right (h n) (pow_le_one₀ (norm_nonneg _) hz.le)
    · exact Eventually.of_forall (fun x => (h1 x).summable)
    · simp_rw [fun x => (h1 x).tsum_eq]
      exact hi
    · filter_upwards with x
      rw [Complex.exp_eq_exp_ℂ]
      convert (NormedSpace.expSeries_div_hasSum_exp (z * (X x:ℂ))).mul_left (W x:ℂ) using 1
      funext n
      simp only [c,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
        Complex.ofReal_natCast,mul_pow]
      ring
  by_cases h0 : m 0 = 0
  · have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h => h 0) (hc 0)).mp h0
    apply (integrable_zero α ℝ μ).congr
    filter_upwards [hz] with x h
    simp [c] at h
    simp [h]
  have htpos (n : ℕ) : 0 ≤ m n * t^n := mul_nonneg (hn n) (pow_nonneg ht n)
  have htint : Summable (fun n => ∫ x, ‖c n x * t^n‖ ∂μ) := by
    refine hsum.congr fun n => ?_
    unfold m
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hp] with x h
    exact (Real.norm_of_nonneg (mul_nonneg (h n) (pow_nonneg ht n))).symm
  have hd := hasSum_integral_of_summable_integral_norm (fun n => (hc n).mul_const (t^n)) htint
  simp_rw [fun x => (hs x t).tsum_eq, integral_mul_const] at hd
  apply Integrable.of_integral_ne_zero
  rw [← hd.tsum_eq]
  exact ne_of_gt (lt_of_lt_of_le (show 0 < m 0 * t^0 by simpa using (hn 0).lt_of_ne (Ne.symm h0))
    (hsum.le_tsum 0 (fun n _ => htpos n)))

/-- A bounded nonnegative Mellin base, positive a.e. No continuation
at Re k ≤ -1 or assumption on the shape of its zero set is needed. -/
theorem mellin {P V : α → ℝ} {G : ℂ → ℂ} {D : ℝ}
    (hp : Measurable P) (hv : Integrable V μ) (hv' : Measurable V)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hb : ∀ᵐ x ∂μ, 0 < P x ∧ Real.log (P x) ≤ D)
    (hg : ∀ k : ℂ, -1 < k.re → AnalyticAt ℂ G k)
    (he : ∀ k : ℂ, 0 < k.re → G k = ∫ x, (P x:ℂ)^k * (V x:ℂ) ∂μ)
    {b : ℝ} (hl : -1 < b) (hu : b ≤ 1) :
    Integrable (fun x => Real.exp (Real.log (P x) * b) * V x) μ := by
  let X (x : α) := D - Real.log (P x)
  let W (x : α) := Real.exp (-X x) * V x
  let F (z : ℂ) := Complex.exp ((z-1) * (D:ℂ)) * G (1-z)
  have hx : Measurable X := measurable_const.sub (Real.measurable_log.comp hp)
  have hw : Measurable W := (Real.measurable_exp.comp hx.neg).mul hv'
  have hi : Integrable (fun x => W x * Real.exp (X x)) μ := by
    simp only [W,mul_right_comm _ (V _), ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    exact hv
  have hf : DifferentiableOn ℂ F (ball 0 2) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hh : -1 < (1-z).re := by
      rw [Complex.sub_re,Complex.one_re]; linarith [Complex.re_le_norm z]
    exact ((show DifferentiableAt ℂ (fun y : ℂ => Complex.exp ((y-1) * (D:ℂ))) z by
      fun_prop).mul ((hg _ hh).differentiableAt.comp z
        (show DifferentiableAt ℂ (fun y : ℂ => 1-y) z by fun_prop))).differentiableWithinAt
  have hF (z : ℂ) (hz : ‖z‖ < 1) :
      F z = ∫ x, (W x:ℂ) * Complex.exp (z * X x) ∂μ := by
    have hh : 0 < (1-z).re := by
      rw [Complex.sub_re,Complex.one_re]; linarith [Complex.re_le_norm z]
    unfold F
    rw [he _ hh, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hb] with x h
    simp only [W,X,Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne'),
      ← Complex.ofReal_log h.1.le]
    rw [← mul_assoc,← Complex.exp_add,mul_right_comm _ (V x:ℂ),← Complex.exp_add]
    congr 2
    ring
  have ht := positive hw hx (hV.mono fun x h => mul_nonneg (Real.exp_pos _).le h)
    (hb.mono fun x h => sub_nonneg.mpr h.2) hi hf hF
    (t := 1-b) (by linarith) (by linarith)
  apply (ht.const_mul (Real.exp (D*b))).congr
  filter_upwards with x
  simp only [W,X]
  rw [mul_right_comm _ (V x),← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end Cue.Landau
