import Cue.JetBase
import Mathlib.Analysis.Analytic.OfScalars

/-! # Convergence and smooth extensions of Frobenius amplitudes

Multiplying a sequence by a fixed falling factorial preserves exponential
growth. Each resulting germ has a smooth extension to the real line. -/
noncomputable section
namespace Cue.SeriesGrowth
open JetBase FormalMultilinearSeries Complex Filter Set
open scoped NNReal ENNReal ContDiff Topology

variable {a : ℕ → ℂ} {R σ t : ℝ}

def Growth (a : ℕ → ℂ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ n : ℕ, ‖a n‖ ≤ C * R^n

def coeff (a : ℕ → ℂ) (l : ℂ) (j n : ℕ) := falling (l+n) j * a n

theorem initial (hR : 1 ≤ R) (ha : ∀ n : ℕ, ‖a n‖ ≤ R^n) : Growth a :=
  ⟨1,R,zero_le_one,lt_of_lt_of_le zero_lt_one hR,by simpa using ha⟩

theorem Growth.next (h : Growth a) (u : ℂ) :
    Growth (fun n => (u + n)*a n) := by
  obtain ⟨C,R,hC,hR,he⟩ := h
  refine ⟨(‖u‖+1)*C,2*R,by positivity,by positivity,fun n => ?_⟩
  have hi : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hb : ‖u+(n:ℂ)‖ ≤ (‖u‖+1)*2^n := by
    refine (norm_add_le u _).trans ?_
    rw [Complex.norm_natCast,add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))) hi
  rw [norm_mul,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul hb (he n) (norm_nonneg _) (by positivity)

theorem Growth.jet (h : Growth a) (l : ℂ) (j : ℕ) : Growth (coeff a l j) := by
  induction j with
  | zero => rw [show coeff a l 0 = a by funext n; simp [coeff,falling_zero]]; exact h
  | succ j ih =>
    convert ih.next (l-j) using 1
    funext n
    rw [coeff,falling_succ,coeff]
    ring

theorem Growth.analytic (h : Growth a) :
    AnalyticAt ℂ (ofScalarsSum a : ℂ → ℂ) 0 := by
  obtain ⟨C,R,_,hR,he⟩ := h
  let r : ℝ≥0 := ⟨R⁻¹, by positivity⟩
  have hp : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (show 0 < (R⁻¹:ℝ) by positivity)
  have hb := (ofScalars ℂ a).le_radius_of_bound C (r := r) (by
    intro n
    rw [ofScalars_norm]
    apply le_trans (mul_le_mul_of_nonneg_right (he n) (by positivity : 0 ≤ (r:ℝ)^n))
    change C * R^n * R⁻¹^n ≤ C
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hR.ne',one_pow,mul_one])
  exact ((ofScalars ℂ a).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hp hb)).hasFPowerSeriesAt.analyticAt

def x (σ t : ℝ) := (σ : ℂ) * (t : ℂ)

def value (a : ℕ → ℂ) (σ t : ℝ) := ∑' n, a n * x σ t ^ n

theorem zero (a : ℕ → ℂ) (σ : ℝ) : value a σ 0 = a 0 := by
  simpa [ofScalars_sum_eq,value,x] using (ofScalarsSum_zero (E := ℂ) a)

theorem smooth_x (σ : ℝ) : ContDiff ℝ ∞ (x σ) :=
  contDiff_const.mul ofRealCLM.contDiff

theorem Growth.smooth (h : Growth a) (σ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (value a σ) t := by
  have ht := (smooth_x σ).continuous.tendsto 0
  rw [show x σ 0 = 0 by simp [x]] at ht
  filter_upwards [ht.eventually h.analytic.eventually_analyticAt] with t ht'
  have hd : ContDiffAt ℂ ∞ (ofScalarsSum a : ℂ → ℂ) (x σ t) := ht'.contDiffAt
  have he : value a σ = (ofScalarsSum a : ℂ → ℂ) ∘ x σ := by
    ext t
    all_goals simp [value,ofScalars_sum_eq]
  rw [he]
  exact (hd.restrict_scalars ℝ).comp t (smooth_x σ).contDiffAt

theorem Growth.limit (h : Growth a) (σ : ℝ) :
    Tendsto (value a σ) (𝓝[>] 0) (𝓝 (a 0)) := by
  have hc : ContDiffAt ℝ ∞ (value a σ) 0 := (h.smooth σ).self_of_nhds
  rw [← zero a σ]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem Growth.extend (h : Growth a) (σ : ℝ) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 0] value a σ := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (h.smooth σ)
  let q (t : ℝ) := 2 - 2*t^2/r^2
  let f (t : ℝ) := Real.smoothTransition (q t) * t
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have hf : ContDiff ℝ ∞ f := (Real.smoothTransition.contDiff.comp hq).mul contDiff_id
  have hb (t : ℝ) : dist (f t) 0 < r := by
    rw [Real.dist_eq,sub_zero]
    rcases lt_or_ge |t| r with ht|ht
    · rw [show |f t| = Real.smoothTransition (q t) * |t| by
        unfold f
        rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) ht
    · have hq' : q t ≤ 0 := by
        apply sub_nonpos.mpr
        exact (le_div_iff₀ (by positivity : 0 < r^2)).mpr (by nlinarith [sq_abs t])
      simpa [f,Real.smoothTransition.zero_of_nonpos hq'] using hr
  refine ⟨value a σ ∘ f,contDiff_iff_contDiffAt.mpr
    (fun t => (hs (hb t)).comp t hf.contDiffAt),?_⟩
  filter_upwards [hq.continuous.continuousAt.eventually (lt_mem_nhds
    (show 1 < q 0 by norm_num [q]))] with t ht
  simp [f,Real.smoothTransition.one_of_one_le (le_of_lt ht)]

theorem Growth.bounded (h : Growth a) (σ : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ n, ‖a n * x σ t ^ n‖ ≤ u n := by
  obtain ⟨C,R,hC,hR,he⟩ := h
  refine ⟨fun n => C*(1/2:ℝ)^n,
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C,?_⟩
  have ht : Continuous (fun t => R * ‖x σ t‖) := continuous_const.mul (smooth_x σ).continuous.norm
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show R * ‖x σ 0‖ < 1/2 by norm_num [x]))] with t ht'
  intro n
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (he n) (by positivity : 0 ≤ ‖x σ t‖^n)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt ht') _) hC

theorem Growth.summable (h : Growth a) (σ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Summable (fun n => a n * x σ t ^ n) := by
  obtain ⟨u,hu,hb⟩ := h.bounded σ
  exact hb.mono fun _ ht => Summable.of_norm_bounded hu ht

end Cue.SeriesGrowth
