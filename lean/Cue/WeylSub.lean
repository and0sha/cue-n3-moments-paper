import Cue.Continuation
import Cue.Equation

/-!
# Physical test pairings in logarithmic radius

In the coordinates t = -log s, the test factors into a single
parameter-independent test and the exponential exp(-2 k t).
-/
noncomputable section
namespace Cue.WeylSub

open ZeroLocus Torus TestFamily Filter Complex
open scoped Topology ContDiff

def pull (φ : ℝ → ℂ) (t : ℝ) :=
  -((6 * (2 * (Real.pi:ℂ))^3)⁻¹) * (Real.exp (-t) : ℂ) * φ (Real.exp (-t))

variable {l r : ℝ} {φ : ℝ → ℂ}

private theorem vanish {s : ℝ} (hs : 0 < s) (h : φ =ᶠ[𝓝 s] 0) :
    pull φ =ᶠ[𝓝 (-Real.log s)] 0 := by
  have ht : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝 (-Real.log s)) (𝓝 s) := by
    simpa only [Function.comp_def, neg_neg, Real.exp_log hs] using
      ((Real.continuous_exp.comp continuous_neg).tendsto (-Real.log s))
  filter_upwards [h.comp_tendsto ht] with t ht
  simp only [pull, show φ (Real.exp (-t)) = 0 from ht, mul_zero, Pi.zero_apply]

theorem test (hl : 0 < l) (hlr : l ≤ r) (h : Test l r φ) :
    Test (-Real.log r) (-Real.log l) (pull φ) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  exact ⟨(contDiff_const.mul (ofRealCLM.contDiff.comp he)).mul (h.1.comp he),
    vanish (hl.trans_le hlr) h.2.2,vanish hl h.2.1⟩

theorem integrand (φ : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    (Real.exp (-t) : ℂ) * (Physical.original z (Real.exp (-t)) * φ (Real.exp (-t))) =
      integrate (weight z) t * (Complex.exp (-2*z*(t:ℂ)) * pull φ t) := by
  have h := (Physical.moment_eq z t).symm.trans (Haar.moment_eq_weight t z)
  have hn : (9:ℂ)^(-z) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have ht : (Real.exp t:ℂ)^(2*z) = Complex.exp (2*z*(t:ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm (t:ℂ)]
  rw [ht,div_eq_mul_inv] at h
  rw [pull, neg_mul, neg_mul, Complex.exp_neg]
  apply mul_left_cancel₀ hn
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2*z*(t:ℂ)))
  have he := mul_inv_cancel₀ (Complex.exp_ne_zero (2*z*(t:ℂ)))
  linear_combination (Real.exp (-t):ℂ) * φ (Real.exp (-t)) * h +
    ((9:ℂ)^(-z)) * (6 * (2 * (Real.pi:ℂ))^3)⁻¹ * integrate (weight z) t *
      (Real.exp (-t):ℂ) * φ (Real.exp (-t)) * he

theorem pairing (hl : 0 < l) (hlr : l ≤ r) (h : Test l r φ) {z : ℂ} (hz : 0 < z.re) :
    (∫ s in l..r, Physical.original z s * φ s) =
      ∫ t in (-Real.log r)..(-Real.log l),
        integrate (weight z) t * (Complex.exp (-2*z*(t:ℂ)) * pull φ t) := by
  have hd (t : ℝ) : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
    apply (hasDerivAt_id' t).neg.exp.congr_deriv
    simp
  have hs := intervalIntegral.integral_comp_smul_deriv
    (a := -Real.log r) (b := -Real.log l) (fun t _ => hd t)
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
    ((Lebesgue.original_continuous hz).mul h.1.continuous)
  simp only [neg_neg, Real.exp_log hl, Real.exp_log (hl.trans_le hlr)] at hs
  change (∫ s in l..r, (Physical.original z * φ) s) = _
  rw [intervalIntegral.integral_symm, ← hs, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [neg_smul, neg_neg, Complex.real_smul]
  exact integrand φ z t

end Cue.WeylSub
