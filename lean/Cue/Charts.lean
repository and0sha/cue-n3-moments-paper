import Cue.MellinGamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Two coordinate changes in the Mellin charts of §4.3

The angular identity holds for any continuous complex amplitude. The
radial change records the exact Mellin density, the integral substitution
including its endpoint and the limit of the smooth multiplier. Localizing the original
integral and proving the uniform estimates for its other variables are
separate issues.
-/

noncomputable section
namespace Cue.Charts
open Real MeasureTheory Set Filter
open scoped Real Topology

private theorem triple_period {g : ℝ → ℂ} (hc : Continuous g)
    (hp : ∀ x, g (x + 2*π) = g x) :
    (∫ x in (0:ℝ)..2*π, g (3 * x)) = ∫ x in (0:ℝ)..2*π, g x := by
  let T := 2*π
  have hadd (a b : ℝ) : (∫ x in a+T..b+T, g x) = ∫ x in a..b, g x := by
    rw [← intervalIntegral.integral_comp_add_right]
    simp only [T, hp]
  have h₁ := hadd 0 T
  rw [zero_add] at h₁
  have h₂ := hadd T (T+T)
  have hadj (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (3:ℝ) ≠ 0), mul_zero,
    show 3 * (2*π) = T+T+T by unfold T; ring, ← hadj 0 (T+T) (T+T+T),
    ← hadj 0 T (T+T), h₂, h₁, Complex.real_smul]
  push_cast
  dsimp only [T]
  ring

/-- Both half-periods and the full frequency-three angular Jacobian.
In particular the factor two remains after integrating all three periods. -/
theorem angular {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ φ in (0:ℝ)..2*π, (sin (3*φ) : ℂ)^2 * f (1-cos (3*φ))) =
      2 * ∫ v in (0:ℝ)..2, (sqrt (v*(2-v)) : ℂ) * f v := by
  let g : ℝ → ℂ := fun x => (sin x : ℂ)^2 * f (1-cos x)
  let G : ℝ → ℂ := fun v => (sqrt (v*(2-v)) : ℂ) * f v
  have hg : Continuous g := by unfold g; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hp (x : ℝ) : g (x + 2*π) = g x := by
    simp only [g, sin_add_two_pi, cos_add_two_pi]
  have he (x : ℝ) : g (2*π-x) = g x := by
    simp only [g, sin_two_pi_sub, cos_two_pi_sub, Complex.ofReal_neg, neg_sq]
  have hhalf : (∫ x in (0:ℝ)..π, g x) = ∫ v in (0:ℝ)..2, G v := by
    have hv (x : ℝ) : HasDerivAt (fun u => 1-cos u) (sin x) x := by
      simpa using (hasDerivAt_cos x).const_sub 1
    have h := intervalIntegral.integral_comp_smul_deriv (a := 0) (b := π)
      (fun x _ => hv x) continuous_sin.continuousOn hG
    norm_num only [cos_zero, cos_pi, sub_self, sub_neg_eq_add, one_add_one_eq_two] at h
    rw [← h]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    have hx' := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    have hs : (1-cos x)*(2-(1-cos x)) = sin x ^ 2 := by
      nlinarith [sin_sq_add_cos_sq x]
    simp only [g, G, Function.comp_apply, hs, sqrt_sq hx', Complex.real_smul]
    ring
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) g (2*π)
  simp only [he, show 2*π-π = π by ring, sub_zero] at hs
  change (∫ φ in (0:ℝ)..2*π, g (3 * φ)) = 2 * ∫ v in (0:ℝ)..2, G v
  rw [triple_period hg hp,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π)
      (hg.intervalIntegrable π (2*π)), ← hs, hhalf, two_mul]

/-- For σ = ±1 and η = σ h this is the positive distance |s−1|. -/
def tau (σ h : ℝ) := 4*h / (1-σ*h)^2

private theorem base_pos {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : h ∈ Ioo (0:ℝ) 1) :
    0 < 1-σ*h := by
  rcases hσ with rfl | rfl <;> linarith [hh.1, hh.2]

theorem tau_distance {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : h ∈ Ioo (0:ℝ) 1) :
    |((1+σ*h)/(1-σ*h))^2-1| = tau σ h := by
  have hp := base_pos hσ hh
  have ht : 0 < tau σ h := div_pos (mul_pos (by norm_num) hh.1) (pow_pos hp 2)
  have he : ((1+σ*h)/(1-σ*h))^2-1 = σ * tau σ h := by
    unfold tau
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos ht]
  rcases hσ with rfl | rfl <;> simp

theorem tau_derivative {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (tau σ) (4*(1+σ*h)/(1-σ*h)^3) h := by
  have hp := base_pos hσ hh
  have hd := ((hasDerivAt_id' h).const_mul (4:ℝ)).div
    ((((hasDerivAt_id' h).const_mul σ).const_sub 1).pow 2) (pow_ne_zero 2 hp.ne')
  convert hd using 1
  dsimp
  field_simp
  ring

/-- The multiplier of h^(w−1) after the radial substitution. -/
def factor (σ : ℝ) (w : ℂ) (h : ℝ) :=
  (4:ℂ)^w * ((1+σ*h : ℝ) : ℂ) / ((1-σ*h : ℝ) : ℂ) ^ (2*w+1)

private theorem power_change {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (w : ℂ) :
    ((4*h / q^2 : ℝ) : ℂ) ^ (w-1) =
      (4:ℂ)^(w-1) * (h : ℂ)^(w-1) / (q : ℂ)^(2*(w-1)) := by
  have hq' : (↑(q^2 : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (sq_nonneg q)]
    exact pi_pos.ne
  have h2 : (q : ℂ) ^ (2*(w-1)) = (↑(q^2 : ℝ) : ℂ) ^ (w-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hq.le (2:ℝ) (w-1)
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (by norm_num) hh.le, Complex.ofReal_inv, Complex.inv_cpow _ _ hq', h2,
      Complex.ofReal_ofNat, div_eq_mul_inv]

theorem tau_mellin {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : h ∈ Ioo (0:ℝ) 1) (w : ℂ) :
    (tau σ h : ℂ)^(w-1) * ((deriv (tau σ) h : ℝ) : ℂ) = (h : ℂ)^(w-1) * factor σ w h := by
  have hp := base_pos hσ hh
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [factor, (tau_derivative hσ hh).deriv, tau, power_change hh.1 hp w,
    show 2*w+1 = 2*(w-1)+3 by ring, Complex.cpow_add _ _ hn, Complex.cpow_ofNat,
    Complex.cpow_sub w 1 (by norm_num : (4:ℂ) ≠ 0), Complex.cpow_one,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Both sides have the same leading multiplier on the face h = 0. -/
theorem factor_limit (σ : ℝ) (w : ℂ) :
    Tendsto (factor σ w) (𝓝[>] (0:ℝ)) (𝓝 ((4:ℂ)^w)) := by
  have hc : ContinuousAt (fun h : ℝ => ((1-σ*h : ℝ) : ℂ) ^ (2*w+1)) 0 :=
    (Complex.continuousAt_ofReal_cpow_const _ _ (.inr (by norm_num : 1-σ*0 ≠ 0))).comp
      (f := fun h : ℝ => 1-σ*h) (by fun_prop)
  have hf : ContinuousAt (factor σ w) 0 :=
    (continuousAt_const.mul (show ContinuousAt (fun h : ℝ => ((1+σ*h : ℝ) : ℂ)) 0 by
      fun_prop)).div hc (by simp)
  have he : factor σ w 0 = (4:ℂ)^w := by simp [factor]
  rw [← he]
  exact hf.tendsto.mono_left nhdsWithin_le_nhds


/-- The substitution also preserves absolute integrability at the endpoint.
The equality of integrals alone would not certify convergence because Lean's
Bochner integral is zero for nonintegrable input. -/
theorem radial_substitution {σ b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb : b ∈ Ioo (0:ℝ) 1)
    (w : ℂ) (f : ℝ → ℂ) :
    (IntegrableOn (fun y : ℝ => (y : ℂ)^(w-1) * f y) (Icc 0 (tau σ b)) ↔
      IntegrableOn (fun x : ℝ => (x : ℂ)^(w-1) * factor σ w x * f (tau σ x)) (Icc 0 b)) ∧
    (∫ y in (0:ℝ)..tau σ b, (y : ℂ)^(w-1) * f y) =
      (∫ x in (0:ℝ)..b, (x : ℂ)^(w-1) * factor σ w x * f (tau σ x)) := by
  have hD (x : ℝ) (hx : x ∈ Icc 0 b) : HasDerivAt (tau σ) (deriv (tau σ) x) x := by
    by_cases hz : x = 0
    · subst x
      have hd : DifferentiableAt ℝ (tau σ) 0 := by
        unfold tau
        fun_prop (disch := norm_num)
      exact hd.hasDerivAt
    have hh : x ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hz), hx.2.trans_lt hb.2⟩
    exact (tau_derivative hσ hh).differentiableAt.hasDerivAt
  have hc : ContinuousOn (tau σ) (Icc 0 b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hm : MonotoneOn (tau σ) (Icc 0 b) := by
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans hb.2⟩
    have hp := base_pos hσ hx'
    have hn : 0 < 1+σ*x := by rcases hσ with rfl | rfl <;> linarith [hx'.1, hx'.2]
    rw [(tau_derivative hσ hx').deriv]
    positivity
  have H (x : ℝ) (hx : x ∈ Icc 0 b) := (hD x hx).hasDerivWithinAt (s := Icc 0 b)
  let g := fun y : ℝ => (y : ℂ)^(w-1) * f y
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Icc H hm g
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc H hm g
  have him := hc.image_Icc_of_monotoneOn hb.1.le hm
  rw [show tau σ 0 = 0 by simp [tau]] at him
  rw [him] at hi he
  have hpos : 0 < tau σ b := div_pos (mul_pos (by norm_num) hb.1) (pow_pos (base_pos hσ hb) 2)
  have hcongr : (fun x => deriv (tau σ) x • g (tau σ x)) =ᶠ[ae (volume.restrict (Icc 0 b))]
      (fun x : ℝ => (x : ℂ)^(w-1) * factor σ w x * f (tau σ x)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans_lt hb.2⟩
    simp only [g, Complex.real_smul, ← mul_assoc]
    rw [mul_comm ((deriv (tau σ) x : ℝ) : ℂ), tau_mellin hσ hx' w]
  refine ⟨hi.trans (integrable_congr hcongr), ?_⟩
  rw [intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hb.1.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact he.trans (integral_congr_ae hcongr)

end Cue.Charts
