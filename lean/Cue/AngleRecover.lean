import Cue.AngleEntire
import Cue.AngleZero
import Cue.BasisLandau

/-! # Recovery of the original angular integral, with no exceptional radii

Landau's positivity argument applies to the measure with constant weight.
It then works for every smooth amplitude by an ordinary compact bound. -/
noncomputable section
namespace Cue.AngleRecover
open Complex MeasureTheory Filter Set Torus AngleSmooth AngleCubic AngleShift AngleEntire
open ZeroLocus hiding B D weight
open scoped ContDiff Topology

def base (R : ℝ → ℝ) (t : ℝ) (a : Angles) := ‖P R (t,a)‖^2

variable {R : ℝ → ℝ} {W : Weight} {k : ℂ} {b : ℝ}

theorem cont (h : Path R) (t : ℝ) : Continuous (base R t) :=
  (((nice h).smooth.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2)

theorem ae (R : ℝ → ℝ) (t : ℝ) : ∀ᵐ a ∂volume.restrict cube, base R t a ≠ 0 := by
  filter_upwards [ae_restrict_of_ae (AngleZero.angular (R t))] with a ha
  rw [base,physical]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)

def continued (R : ℝ → ℝ) (W : Weight) (k : ℂ) (t : ℝ) :=
  (scale k ^2)⁻¹ * E R W k t

theorem reg (h : Path R) (hw : Nice W) (hk : scale k ≠ 0) (n : ℕ) :
    AngleJet.Reg n (continued R W) k :=
  (AngleEntire.reg h hw k n).mul (((analytic k).pow 2).inv (pow_ne_zero _ hk))

theorem log_bound (h : Path R) (t : ℝ) :
    ∃ D, ∀ᵐ a ∂volume.restrict cube, 0 < base R t a ∧ Real.log (base R t a) ≤ D := by
  obtain ⟨D,hD⟩ := cube_compact.exists_bound_of_continuousOn (cont h t).continuousOn
  refine ⟨D,?_⟩
  filter_upwards [ae R t,ae_restrict_mem cube_compact.measurableSet] with a ha hm
  have hp := lt_of_le_of_ne (show 0 ≤ base R t a from sq_nonneg _) ha.symm
  have hh := hD a hm
  rw [Real.norm_of_nonneg hp.le] at hh
  exact ⟨hp,by linarith [Real.log_le_sub_one_of_pos hp]⟩

theorem one (h : Path R) (hb : -1 < b) (hu : b ≤ 1) (t : ℝ) :
    IntegrableOn (fun a => (base R t a : ℂ)^(b:ℂ)) cube := by
  obtain ⟨D,hd⟩ := log_bound h t
  let G := fun z => continued R (fun _ => 1) z t
  have ha (z : ℂ) (hz : ‖1-z‖ < 2) : AnalyticAt ℂ G z := by
    have he := Complex.re_le_norm (1-z)
    rw [sub_re,one_re] at he
    exact (reg h (const 1) (nz (by linarith : -1 < z.re)) 0).basic.par t
  have he (z : ℂ) (hz : ‖1-z‖ < 1) :
      G z = ∫ a in cube, (base R t a : ℂ)^z * ((1:ℝ):ℂ) := by
    have hy := Complex.re_le_norm (1-z)
    rw [sub_re,one_re] at hy
    have hp : 0 < z.re := by linarith
    unfold G continued
    rw [positive h (const 1) hp,inv_mul_cancel_left₀ (pow_ne_zero _ (nz (by linarith)))]
    simp only [moment,pair,integrate,AnglePower.value,base,ofReal_one]
  have hi := BasisLandau.disk (V := fun _ => 1) (cont h t).measurable
    (integrableOn_const cube_compact.measure_lt_top.ne) measurable_const
    (Eventually.of_forall fun _ => zero_le_one) hd ha he hb hu
  refine hi.mono' ((Complex.measurable_ofReal.comp (cont h t).measurable).pow measurable_const).aestronglyMeasurable ?_
  filter_upwards [hd] with a hh
  rw [norm_cpow_eq_rpow_re_of_pos hh.1,ofReal_re,Real.rpow_def_of_pos hh.1,mul_one]

theorem weight (h : Path R) (hw : Nice W) (hk : -1 < k.re) (t : ℝ) :
    IntegrableOn (fun a => (base R t a : ℂ)^k * W (t,a)) cube := by
  have hw' : Continuous (fun a => W (t,a)) :=
    hw.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  by_cases hp : 0 < k.re
  · have hc : Continuous (fun a => (base R t a : ℂ)^k) :=
      continuous_iff_continuousAt.mpr fun a =>
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inl hp)).comp (f := base R t)
          (cont h t).continuousAt
    exact (hc.mul hw').continuousOn.integrableOn_compact cube_compact
  obtain ⟨C,hC⟩ := cube_compact.exists_bound_of_continuousOn hw'.continuousOn
  have hi := one h hk (by linarith) t
  apply (hi.norm.const_mul C).mono'
    (((Complex.measurable_ofReal.comp (cont h t).measurable).pow measurable_const).mul hw'.measurable).aestronglyMeasurable
  filter_upwards [ae R t,ae_restrict_mem cube_compact.measurableSet] with a ha hm
  have ht := lt_of_le_of_ne (show 0 ≤ base R t a from sq_nonneg _) ha.symm
  rw [Function.comp_apply,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,norm_cpow_eq_rpow_re_of_pos ht,ofReal_re,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ hm) (Real.rpow_nonneg ht.le _)

theorem par (h : Path R) (hw : Nice W) (hk : -1 < k.re) (t : ℝ) :
    AnalyticAt ℂ (fun z => moment R W z t) k := by
  obtain ⟨b,hb,hb'⟩ := exists_between hk
  simp only [moment,pair,integrate,AnglePower.value]
  exact Haar.analytic_above cube_compact (cont h t) ((ae R t).mono fun _ hn => .inl hn)
    b (weight h hw (k := b) (by simpa using hb) t) hb'

theorem agree (h : Path R) (hw : Nice W) (hk : -1 < k.re) :
    continued R W k = moment R W k := by
  funext t
  have hc : AnalyticOnNhd ℂ (fun z => continued R W z t) {z | -1 < z.re} :=
    fun z hz => (reg h hw (nz hz) 0).basic.par t
  apply hc.eqOn_of_preconnected_of_eventuallyEq (g := fun z => moment R W z t)
    (fun _ hz => par h hw hz t) (convex_halfSpace_gt Complex.reLm.isLinear (-1)).isPreconnected
    (show -1 < (1:ℂ).re by norm_num) _ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 0 < (1:ℂ).re by norm_num)] with z hz
  rw [continued,positive h hw hz,inv_mul_cancel_left₀ (pow_ne_zero _ (nz (by linarith : -1 < z.re)))]

theorem jets (h : Path R) (hw : Nice W) (hk : -1 < k.re) (n : ℕ) :
    AngleJet.Reg n (moment R W) k := by
  apply (reg h hw (nz hk) n).congr
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hk] with z hz
  exact agree h hw hz

end Cue.AngleRecover
