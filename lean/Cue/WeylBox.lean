import Cue.Landau
import Cue.PairNextAE
import Cue.LogPeriod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The actual integral in the strip
Cut off on a slightly larger interval. Apply positivity to the unnormalized
log-radius Mellin integral to prove local absolute convergence, including
across the walls. No pointwise claim at an exceptional radius is needed. -/
noncomputable section
namespace Cue.WeylBox
open MeasureTheory Set Filter Metric ZeroLocus Torus TestFamily
open scoped Topology ContDiff

def base (p : Point) : ℝ := ‖A p‖^2
def density (p : Point) : ℝ := ‖Δ (0,p.2)‖^2
def box (l r : ℝ) := Icc l r ×ˢ cube
def kernel (k : ℂ) (p : Point) := (base p:ℂ)^k * (density p:ℂ)
def factor (k : ℂ) := -LogPeriod.scale k

theorem continuous_base : Continuous base := (smooth_A (n := 0)).continuous.norm.pow _
theorem continuous_density : Continuous density :=
  ((smooth_Δ (n := 0)).continuous.comp (continuous_const.prodMk continuous_snd)).norm.pow _

theorem compact (l r : ℝ) : IsCompact (box l r) := isCompact_Icc.prod cube_compact
theorem positive : ∀ᵐ p, 0 < base p := by
  filter_upwards [PairNextAE.nonzero] with p hp
  exact pow_pos (norm_pos_iff.mpr hp) _
theorem nonzero (k : ℂ) : factor k ≠ 0 := by
  have hn : (9:ℂ)^(-k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  unfold factor LogPeriod.scale
  simp only [neg_neg]
  exact div_ne_zero hn (by exact_mod_cast
    (show (6:ℝ)*(2*Real.pi)^3 ≠ 0 by positivity))

variable {l r : ℝ} {k : ℂ}

theorem initial (l r : ℝ) (hk : 0 < k.re) : IntegrableOn (kernel k) (box l r) := by
  apply ContinuousOn.integrableOn_compact (compact l r)
  apply Continuous.continuousOn
  apply Continuous.mul _ (Complex.continuous_ofReal.comp continuous_density)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact (Complex.continuousAt_ofReal_cpow _ _ (.inl hk)).comp
    (f := fun p => (base p,k)) (continuous_base.prodMk continuous_const).continuousAt

theorem pair (hlr : l ≤ r) (φ : ℝ → ℂ)
    (hi : IntegrableOn (fun p => kernel k p * φ p.1) (box l r)) :
    (∫ t in l..r, Haar.moment t k * φ t) =
      factor k * ∫ p in box l r, kernel k p * φ p.1 := by
  rw [Measure.volume_eq_prod] at hi
  rw [intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc,
    Measure.volume_eq_prod (α := ℝ) (β := Angles), box, setIntegral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Haar.moment, Haar.powerIntegral,kernel,base,density,factor,LogPeriod.scale,
    neg_neg,integral_mul_const]
  rw [mul_assoc]

theorem weighted (l r : ℝ) (hi : IntegrableOn (kernel k) (box l r))
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    IntegrableOn (fun p => kernel k p * φ p.1) (box l r) := by
  obtain ⟨C,hC⟩ := (compact l r).exists_bound_of_continuousOn
    (hφ.comp (continuous_fst (Y := Angles))).continuousOn
  exact hi.mul_bdd (hφ.comp continuous_fst).aestronglyMeasurable
    ((ae_restrict_mem (compact l r).measurableSet).mono fun p h => hC p h)

theorem tested (hlr : l ≤ r) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ht : Test l r (fun t => (φ t:ℂ))) (hn : ∀ t, 0 ≤ φ t)
    {b : ℝ} (hb : -1 < b) (hb' : b ≤ 1) :
    IntegrableOn (fun p => Real.exp (Real.log (base p) * b) * (density p * φ p.1))
      (box l r) := by
  let G (z : ℂ) := (LogPeriod.family hlr).eval z (fun t => (φ t:ℂ)) / factor z
  have hh (z : ℂ) (hz : -1 < z.re) : AnalyticAt ℂ G z :=
    (LogPeriod.holomorphic hlr hz _ ht).div
      ((LogPeriod.entire.analyticAt z).neg) (nonzero z)
  have he (z : ℂ) (hz : 0 < z.re) :
      G z = ∫ p in box l r, (base p:ℂ)^z * ((density p * φ p.1 : ℝ) : ℂ) := by
    unfold G
    rw [LogPeriod.agreement hlr ht hz,
      pair hlr _ (weighted l r (initial _ _ hz) ht.1.continuous),mul_div_cancel_left₀ _ (nonzero z)]
    simp only [kernel,mul_assoc,Complex.ofReal_mul]
  have hv := continuous_density.mul (hφ.continuous.comp (continuous_fst (Y := Angles)))
  obtain ⟨C,hC⟩ := (compact l r).exists_bound_of_continuousOn continuous_base.continuousOn
  apply Landau.mellin (D := C) continuous_base.measurable
    (hv.continuousOn.integrableOn_compact (compact l r)) hv.measurable
    (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hn _)) _ hh he hb hb'
  filter_upwards [ae_restrict_of_ae positive, ae_restrict_mem (compact l r).measurableSet] with p hp hk
  refine ⟨hp,?_⟩
  have hc := hC p hk
  rw [Real.norm_of_nonneg hp.le] at hc
  linarith [Real.log_le_sub_one_of_pos hp]

private theorem cutoff (l r : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Test (l-2) (r+2) (fun t => (φ t:ℂ)) ∧
      (∀ t, 0 ≤ φ t) ∧ ∀ t ∈ Icc l r, φ t = 1 := by
  let φ (t : ℝ) := Real.smoothTransition (t-l+1) * Real.smoothTransition (r-t+1)
  have hd : ContDiff ℝ ∞ φ := by unfold φ; fun_prop
  refine ⟨φ,hd,⟨Complex.ofRealCLM.contDiff.comp hd,?_,?_⟩,
    fun t => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  · filter_upwards [gt_mem_nhds (show l-2 < l-1 by linarith)] with t ht
    simp [φ,Real.smoothTransition.zero_of_nonpos (show t-l+1 ≤ 0 by linarith)]
  · filter_upwards [lt_mem_nhds (show r+1 < r+2 by linarith)] with t ht
    simp [φ,Real.smoothTransition.zero_of_nonpos (show r-t+1 ≤ 0 by linarith)]
  · rintro t ⟨ht,h⟩
    simp [φ,Real.smoothTransition.one_of_one_le (show 1 ≤ t-l+1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ r-t+1 by linarith)]

/-- Joint absolute convergence on every bounded log-radius interval,
with the original Haar density and arbitrary complex exponent. -/
theorem absolute (hlr : l ≤ r) (hk : -1 < k.re) :
    IntegrableOn (kernel k) (box l r) := by
  by_cases h : 0 < k.re
  · exact initial _ _ h
  obtain ⟨φ,hd,ht,hn,h1⟩ := cutoff l r
  have hs : box l r ⊆ box (l-2) (r+2) :=
    Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) (Subset.refl _)
  have hi := (tested (by linarith : l-2 ≤ r+2) hd ht hn hk (by linarith)).mono_set hs
  have he : kernel k =ᵐ[volume.restrict (box l r)]
      fun p => Complex.exp ((Real.log (base p):ℂ)*k) * (density p:ℂ) := by
    filter_upwards [ae_restrict_of_ae positive] with p hp
    rw [kernel, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le]
  refine hi.mono' (AEStronglyMeasurable.congr ?_ he.symm) ?_
  · exact (((Complex.measurable_ofReal.comp (Real.measurable_log.comp
      continuous_base.measurable)).mul_const k).cexp.mul
        continuous_density.measurable.complex_ofReal).aestronglyMeasurable
  · filter_upwards [he,ae_restrict_mem (compact l r).measurableSet] with p hp hm
    rw [hp,h1 _ hm.1,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real,Real.norm_of_nonneg
        (show 0 ≤ density p from sq_nonneg _),mul_one]

/-- The angular fibers converge at almost every radius. -/
theorem slices (hlr : l ≤ r) (hk : -1 < k.re) :
    ∀ᵐ t ∂volume.restrict (Icc l r), IntegrableOn (fun a => kernel k (t,a)) cube := by
  have hi := absolute hlr hk
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact hi.prod_right_ae

theorem analytic (hlr : l ≤ r) (hk : -1 < k.re) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    AnalyticAt ℂ (fun z => ∫ t in l..r, Haar.moment t z * φ t) k := by
  let V (p : Point) := (density p:ℂ) * φ p.1
  obtain ⟨b,hb,hbk⟩ := exists_between hk
  have hi := weighted l r (absolute hlr (k := (b:ℂ)) hb) hφ
  have ha : AnalyticAt ℂ (Haar.powerIntegral volume (box l r) base V) k := by
    apply Haar.analytic_above (compact l r) continuous_base _ b _ hbk
    · exact (ae_restrict_of_ae positive).mono fun _ hp => Or.inl hp.ne'
    · simpa only [V,kernel,mul_assoc] using hi
  apply (((LogPeriod.entire.analyticAt k).neg).mul ha).congr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with z hz
  rw [pair hlr φ (weighted _ _ (absolute hlr hz) hφ)]
  simp only [Pi.mul_apply,Pi.neg_apply,factor,Haar.powerIntegral,V,kernel,mul_assoc]

theorem unique {F G : ℂ → ℂ} (hF : ∀ z : ℂ, -1 < z.re → AnalyticAt ℂ F z)
    (hG : ∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z)
    (he : ∀ z : ℂ, 0 < z.re → F z = G z) (hk : -1 < k.re) : F k = G k := by
  have ha : AnalyticOnNhd ℂ F {z : ℂ | -1 < z.re} := hF
  refine ha.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_gt Complex.reLm.isLinear (-1)).isPreconnected
    (z₀ := 1) (show -1 < (1:ℂ).re by norm_num) ?_ hk
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 0 < (1:ℂ).re by norm_num)] with z hz using he z hz

theorem agreement (hlr : l ≤ r) (hk : -1 < k.re) {φ : ℝ → ℂ} (hφ : Test l r φ) :
    (LogPeriod.family hlr).eval k φ = ∫ t in l..r, Haar.moment t k * φ t :=
  unique (F := fun z => (LogPeriod.family hlr).eval z φ)
    (G := fun z => ∫ t in l..r, Haar.moment t z * φ t)
    (fun _ hz => LogPeriod.holomorphic hlr hz _ hφ)
    (fun _ hz => analytic hlr hz hφ.1.continuous)
    (fun _ hz => LogPeriod.agreement hlr hφ hz) hk

end Cue.WeylBox
