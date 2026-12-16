import Cue.Connection
import Cue.Physical

/-!
# A strip comparison before beta evaluation

This entry point starts from the two-dimensional integrals and the
cutoff of the actual physical moment. The profile identities are needed
only on an open patch inside the common convergence strip. All Mellin
continuation and coefficient extraction after this input is proved.
-/
noncomputable section
namespace Cue.Strip
open Cue.Cone Cue.Mellin Cue.Frobenius Cue.Connection Cue.Endpoint
open MeasureTheory Complex Filter
open scoped Topology Real

def H (g : ℝ → ℝ) (c : ℝ) (k w : ℂ) :=
  ∫ z, scaledKernel k w c g z ∂halfPlane

def physical (σ : ℝ) (χ : ℝ → ℂ) (k : ℂ) (t : ℝ) :=
  χ t * Physical.original k (1 + σ*t)

/-- The raw local formula to be checked on each side. The small parameter
is |s−1|. The two profiles include the Jacobians, cutoffs, and remaining
angular integrations. No values of the connection coefficients enter. -/
structure LocalFormula (s : Profiles) (k : ℂ) (σ : ℝ) (χ : ℝ → ℂ) (e : Expansion) where
  cutoff : χ =ᶠ[𝓝 0] (fun _ => 1)
  expansion : ∀ t : ℝ, 0 < t → physical σ χ k t = e.physical k t
  R : ℂ → ℂ
  meromorphic : Meromorphic R
  regular : Profiles.Regular k R
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2 * k.re - 1
  charts : ∀ᶠ w in 𝓝 z, mellin (physical σ χ k) w =
    raw s.unscaled (w - w₄ k) +
      H (fun y => 1 + σ*y) 6 k w * raw s.radial (2*(w-w₃ k)) +
      H (fun y => 1 + σ*y) 1 k w * raw s.pair (w-w₂ k) + R w

def scaled (k : ℂ) (s : Profiles) : Profiles where
  unscaled := s.unscaled
  radial x := transverseScale k 6 * s.radial x
  pair x := transverseScale k 1 * s.pair x
  h₄ := s.h₄
  h₃ := contDiff_const.mul s.h₃
  h₂ := contDiff_const.mul s.h₂

variable {k : ℂ} {s : Profiles} {σ : ℝ} {χ : ℝ → ℂ} {e : Expansion}

private theorem raw_scale (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    raw (fun x => c * f x) z = c * raw f z := by
  unfold raw
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem reduction (h : LocalFormula s k σ χ e) (J : ℂ → ℂ)
    (hh : ∀ w : ℂ, 0 < w.re → w.re < -2 * k.re - 1 →
      ∀ c : ℝ, 0 < c → H (fun y => 1 + σ*y) c k w = transverseScale k c * J w) :
    (scaled k s).Represents e k J := by
  refine ⟨h.R, h.z, h.meromorphic, h.regular, h.lower, ?_⟩
  filter_upwards [h.charts, (isOpen_lt continuous_const continuous_re).mem_nhds h.lower,
    (isOpen_lt continuous_re continuous_const).mem_nhds h.upper] with w he hlo hhi
  have he' : mellin (physical σ χ k) w = mellin (e.physical k) w := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [h.expansion t ht]
  rw [← he', he, hh w hlo hhi 6 (by norm_num), hh w hlo hhi 1 (by norm_num)]
  simp only [scaled, raw_scale]
  ring

private theorem scale_ne (hk : Nonresonant k) {c : ℝ} (hc : 0 < c) :
    transverseScale k c ≠ 0 := by
  have hn := radialFactor_ne hk
  unfold radialFactor at hn
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hc.ne')))
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2

/-- The ratios (4.5) from the untransformed two-sided models.
It remains to construct LocalFormula from the Weyl charts. -/
theorem connection (hk : Nonresonant k) (hk' : -1 < k.re)
    (h₄ : s.unscaled 0 ≠ 0) (h₃ : s.radial 0 ≠ 0) (h₂ : s.pair 0 ≠ 0)
    {left right : Expansion}
    (hl : LocalFormula s k (-1) χ left) (hr : LocalFormula s k 1 χ right) :
    left.F₄ 0 / right.F₄ 0 = 1 ∧
    left.F₃ 0 / right.F₃ 0 = 2 * cos (π * k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π * k) := by
  refine (scaled k s).ratios hk hk' h₄
    (mul_ne_zero (scale_ne hk (by norm_num : (0:ℝ)<6)) h₃)
    (mul_ne_zero (scale_ne hk zero_lt_one) h₂)
    left right (reduction hl _ ?_) (reduction hr _ ?_)
  · intro w a b c hc
    simpa only [H, neg_one_mul, ← sub_eq_add_neg] using (halfPlane_models hk' a b hc).2.2
  · intro w a b c hc
    simpa only [H, one_mul] using (halfPlane_models hk' a b hc).1.2

end Cue.Strip
