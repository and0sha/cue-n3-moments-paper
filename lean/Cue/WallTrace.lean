import Cue.WallMonotone
import Cue.WallSmooth

/-! # Exterior boundary values at s = 1

A bound along the exterior real radius gives integrability of the negative
powers at the wall by Fatou. Radial monotonicity then supplies a common
dominating function for nearby radii, for every complex k with Re k > -1.
Zeros of the base cause no exceptions, since the Weyl density vanishes
there. -/
noncomputable section
namespace Cue.WallTrace
open MeasureTheory Set Filter Torus Physical WallSmooth WeylAE Complex
open ZeroLocus hiding B D weight
open scoped Topology ENNReal

def Bound := ∀ b : ℝ, -1 < b → b < 0 → ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
    (∫ a in cube, ‖weight (b:ℂ) s a‖) ≤ C

theorem continuous_B : Continuous (fun p : Point => B p.1 p.2) := by
  simp only [B,deriv_norm]
  simp_rw [fun a z => (cubic_deriv a z).deriv]
  have hh : Continuous (fun p : Point => (Real.sqrt p.1:ℂ)) := by fun_prop
  have hm : Continuous (fun p : Point => ((0:ℝ),p.2)) := continuous_const.prodMk continuous_snd
  exact (((continuous_const.mul (hh.pow 2)).sub
    ((continuous_const.mul hh).mul ((smooth_e₁ (n := 1)).continuous.comp hm))).add
      ((smooth_e₂ (n := 1)).continuous.comp hm)).norm.pow 2

theorem continuous_slice (s : ℝ) : Continuous (B s) := by
  simpa only [Function.comp_def] using
    continuous_B.comp (show Continuous (fun a : Angles => (s,a)) by fun_prop)

theorem measurable (k : ℂ) (s : ℝ) : Measurable (weight k s) :=
  (((Complex.measurable_ofReal.comp (continuous_slice s).measurable).pow measurable_const).mul
    smooth_D.continuous.measurable)

theorem exterior (k : ℂ) {s : ℝ} (hs : 1 < s) : IntegrableOn (weight k s) cube := by
  apply ContinuousOn.integrableOn_compact cube_compact
  apply Continuous.continuousOn
  apply Continuous.mul _ smooth_D.continuous
  exact continuous_iff_continuousAt.mpr fun a =>
    (Complex.continuousAt_ofReal_cpow_const _ _ (.inr (WallMonotone.pos a hs).ne')).comp
      (f := B s) (continuous_slice s).continuousAt

theorem pointwise (k : ℂ) (a : Angles) : ContinuousAt (fun s => weight k s a) (1:ℝ) := by
  by_cases ha : B 1 a = 0
  · simp only [weight,WallMonotone.regular a ha,mul_zero]
    exact continuousAt_const
  · have hc : Continuous (fun s => B s a) := by
      simpa only [Function.comp_def] using
        continuous_B.comp (show Continuous (fun s : ℝ => (s,a)) by fun_prop)
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (.inr ha)).comp
      (f := fun s => B s a) hc.continuousAt).mul continuousAt_const

theorem negative (bound : Bound) {b : ℝ} (hb : -1 < b) (hb' : b < 0) :
    IntegrableOn (weight (b:ℂ) 1) cube := by
  obtain ⟨C,hC⟩ := bound b hb hb'
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[>] (1:ℝ))
  let μ := volume.restrict cube
  let f := fun n : ℕ => fun a => ‖weight (b:ℂ) (s n) a‖ₑ
  have he (a : Angles) : ‖weight (b:ℂ) 1 a‖ₑ = liminf (fun n => f n a) atTop :=
    ((pointwise b a).tendsto.comp (hs.mono_right nhdsWithin_le_nhds)).enorm.liminf_eq.symm
  refine ⟨(measurable _ _).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  simp_rw [he]
  have hc : ∀ᶠ n in atTop, (∫⁻ a, f n a ∂μ) ≤ ENNReal.ofReal C := by
    filter_upwards [hs.eventually hC,hs.eventually self_mem_nhdsWithin] with n hn hn'
    have hi := exterior b (show 1 < s n from hn')
    exact (ofReal_integral_norm_eq_lintegral_enorm hi).ge.trans (ENNReal.ofReal_le_ofReal hn)
  have hf := lintegral_liminf_le (μ := μ) (f := f)
    (fun n => (measurable _ _).enorm)
  exact lt_of_le_of_lt (hf.trans (le_trans liminf_le_limsup (limsup_le_of_le (h := hc)))) ENNReal.ofReal_lt_top

variable {k : ℂ}

private theorem choose (hk : -1 < k.re) : ∃ b : ℝ, -1 < b ∧ b < 0 ∧ b < k.re := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (by norm_num : (-1:ℝ) < 0) hk)
  exact ⟨b,hb,(lt_min_iff.mp hb').1,(lt_min_iff.mp hb').2⟩

theorem analytic (bound : Bound) (hk : -1 < k.re) :
    AnalyticAt ℂ (fun z => original z 1) k := by
  obtain ⟨b,hb,hb',hb₀⟩ := choose hk
  exact analyticAt_const.mul (Haar.analytic_above cube_compact (continuous_slice 1)
    (Eventually.of_forall (fun a => or_iff_not_imp_left.mpr
      (fun h => WallMonotone.regular a (not_not.mp h)))) b (negative bound hb hb') hb₀)

theorem monotone_norm {s b : ℝ} (hs : 1 ≤ s) (hb : b ≤ 0) (a : Angles) :
    ‖weight (b:ℂ) s a‖ ≤ ‖weight (b:ℂ) 1 a‖ := by
  by_cases ha : B 1 a = 0
  · simp [weight,WallMonotone.regular a ha]
  have hpos : 0 < B 1 a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
  have hm := WallMonotone.mono a le_rfl hs
  simp only [weight,norm_mul,norm_cpow_eq_rpow_re_of_pos hpos,
    norm_cpow_eq_rpow_re_of_pos (hpos.trans_le hm),ofReal_re]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hpos hm hb) (norm_nonneg _)

theorem dominated (bound : Bound) (hk : -1 < k.re) :
    ∃ g : Angles → ℝ, IntegrableOn g cube ∧
      ∀ s ∈ Icc (1:ℝ) 2, ∀ a ∈ cube, ‖weight k s a‖ ≤ g a := by
  obtain ⟨b,hb,hb',hb₀⟩ := choose hk
  let f := fun p : Point => (B p.1 p.2:ℂ)^(k-b)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun p =>
    (Complex.continuousAt_ofReal_cpow_const _ _
      (.inl (by rw [sub_re,ofReal_re];linarith : 0 < (k-b).re))).comp
      (f := fun p : Point => B p.1 p.2) continuous_B.continuousAt
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2) |>.prod cube_compact).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨_,(negative bound hb hb').norm.const_mul C,?_⟩
  intro s hs a ha
  have hmul : weight k s a = f (s,a) * weight (b:ℂ) s a := by
    by_cases hz : B s a = 0
    · have h₁ : B 1 a = 0 := le_antisymm ((WallMonotone.mono a le_rfl hs.1).trans hz.le)
        (sq_nonneg _)
      simp [weight,WallMonotone.regular a h₁]
    · simp only [weight,f,← mul_assoc,← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz),
        sub_add_cancel]
  rw [hmul,norm_mul]
  exact mul_le_mul (hC (s,a) ⟨hs,ha⟩) (monotone_norm hs.1 hb'.le a) (norm_nonneg _)
    ((norm_nonneg _).trans (hC (s,a) ⟨hs,ha⟩))

theorem integrable (bound : Bound) (hk : -1 < k.re) : IntegrableOn (weight k 1) cube := by
  obtain ⟨g,hg,h⟩ := dominated bound hk
  exact hg.mono' (measurable _ _).aestronglyMeasurable
    ((ae_restrict_mem cube_compact.measurableSet).mono fun a ha => h 1 (by simp) a ha)

theorem limit (bound : Bound) (hk : -1 < k.re) :
    Tendsto (original k) (𝓝[>] (1:ℝ)) (𝓝 (original k 1)) := by
  obtain ⟨g,hg,h⟩ := dominated bound hk
  apply Tendsto.const_mul normFactor
  apply tendsto_integral_filter_of_dominated_convergence (F := weight k)
    (f := weight k 1) g (Eventually.of_forall fun s => (measurable _ s).aestronglyMeasurable)
    _ hg (Eventually.of_forall fun a =>
      (pointwise k a).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with s hs hs'
  exact (ae_restrict_mem cube_compact.measurableSet).mono
    fun a ha => h s ⟨le_of_lt hs,le_of_lt hs'⟩ a ha

end Cue.WallTrace
