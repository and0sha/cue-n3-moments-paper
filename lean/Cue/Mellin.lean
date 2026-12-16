import Cue.Cone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The two scaled Mellin residues in Proposition 4.4

The input here is the pair of beta expressions obtained by splitting
the Mellin models at 1. No convergence of the original integrals at the
poles is assumed. The reduction to these models and the equality of the
two unscaled residues are analytical steps in the paper.
-/

noncomputable section
namespace Cue.Mellin

open Complex Cue.Cone
open scoped Real

def p (k : ℂ) := 2 * k + 2

private theorem pi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem sin_ne {x : ℂ} (h : ∀ n : ℤ, x ≠ n) : sin (π * x) ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hz
  apply h n
  exact mul_left_cancel₀ pi_ne (hn.trans (mul_comm _ _))

theorem sine_p_ne {k : ℂ} (hk : Nonresonant k) : sin (π * p k) ≠ 0 := by
  apply sin_ne
  intro n hn
  apply hk.1 (2 * n - 4)
  unfold p at hn
  push_cast
  linear_combination 2 * hn

private theorem sine_w₃_ne {k : ℂ} (hk : Nonresonant k) : sin (π * w₃ k) ≠ 0 := by
  apply sin_ne
  intro n hn
  apply hk.2 (-n - 5)
  unfold w₃ at hn
  push_cast
  linear_combination -hn

private theorem sine_w₃p_ne {k : ℂ} (hk : Nonresonant k) :
    sin (π * (w₃ k + p k)) ≠ 0 := by
  apply sin_ne
  intro n hn
  apply hk.1 (-4 * n - 12)
  unfold w₃ p at hn
  push_cast
  linear_combination -4 * hn

private theorem sine_w₂_ne {k : ℂ} (hk : Nonresonant k) : sin (π * w₂ k) ≠ 0 := by
  apply sin_ne
  intro n hn
  apply hk.1 (-2 * n - 5)
  unfold w₂ at hn
  push_cast
  linear_combination -2 * hn

private theorem sine_w₂p (k : ℂ) : sin (π * (w₂ k + p k)) = -1 := by
  rw [show (π : ℂ) * (w₂ k + p k) = -(π / 2) by unfold w₂ p; ring,
    sin_neg, sin_pi_div_two]

theorem sine_p (k : ℂ) : sin (π * p k) = sin (2 * (π * k)) := by
  rw [show (π : ℂ) * p k = 2 * (π * k) + 2 * π by unfold p; ring, sin_add_two_pi]

/-- Sine ratio from Euler reflection at a general parameter. -/
def sineRatio (w t : ℂ) := (sin (π * (w + t)) + sin (π * w)) / sin (π * t)

/-- The trigonometric part of the residue with exponent 3k + 5. -/
theorem sineRatio₃ {k : ℂ} (hk : Nonresonant k) :
    sineRatio (w₃ k) (p k) = 2 * cos (π * k) := by
  unfold sineRatio
  apply (div_eq_iff (sine_p_ne hk)).mpr
  rw [sine_p,
      show (π : ℂ) * (w₃ k + p k) = -((2 * (π * k) - π * k) + π + 2 * π) by
        unfold w₃ p; ring,
      show (π : ℂ) * w₃ k = -((2 * (π * k) + π * k) + π + 2 * π + 2 * π) by
        unfold w₃; ring]
  simp only [sin_neg, sin_add_two_pi, sin_add_pi, neg_neg]
  rw [sin_sub, sin_add]
  ring

/-- The trigonometric part of the residue with exponent 2k + 5/2. -/
theorem sineRatio₂ {k : ℂ} (hk : Nonresonant k) :
    sineRatio (w₂ k) (p k) = -cot (π * k) := by
  have hn := sine_p_ne hk
  rw [sine_p, sin_two_mul] at hn
  have hs : sin (π * k) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  unfold sineRatio
  apply (div_eq_iff (sine_p_ne hk)).mpr
  rw [sine_w₂p, sine_p,
      show (π : ℂ) * w₂ k = -(2 * (π * k) + π / 2 + 2 * π) by unfold w₂; ring,
      sin_neg, sin_add_two_pi, sin_add_pi_div_two, cos_two_mul, sin_two_mul,
      cot_eq_cos_div_sin]
  field_simp
  ring

/-- Euler's beta expression, parametrized by the function in the
reflection formula. All divisions in the next lemma are justified. -/
def beta (G : ℂ → ℂ) (x y : ℂ) := G x * G y / G (x + y)
def Jplus (G : ℂ → ℂ) (w t : ℂ) := beta G w (1 - w - t)
def Jminus (G : ℂ → ℂ) (w t : ℂ) := beta G w t + beta G (1 - w - t) t

def Reflection (G : ℂ → ℂ) : Prop :=
  ∀ x, G x * G (1 - x) = π / sin (π * x)

private theorem pair_ne {G : ℂ → ℂ} (hG : Reflection G) {x : ℂ}
    (hx : sin (π * x) ≠ 0) : G x ≠ 0 ∧ G (1 - x) ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [hG x]
  exact div_ne_zero pi_ne hx

theorem betaReduction {G : ℂ → ℂ} (hG : Reflection G) {w t : ℂ}
    (hw : sin (π * w) ≠ 0) (ht : sin (π * t) ≠ 0)
    (hs : sin (π * (w + t)) ≠ 0) :
    Jplus G w t ≠ 0 ∧ Jminus G w t / Jplus G w t = sineRatio w t := by
  obtain ⟨gw, gw'⟩ := pair_ne hG hw
  obtain ⟨gt, gt'⟩ := pair_ne hG ht
  obtain ⟨gs, gs'⟩ := pair_ne hG hs
  unfold Jplus Jminus beta
  rw [show w + (1 - w - t) = 1 - t by ring, show 1 - w - t + t = 1 - w by ring,
      show 1 - w - t = 1 - (w + t) by ring]
  refine ⟨div_ne_zero (mul_ne_zero gw gs') gt', ?_⟩
  calc
    _ = (G t * G (1-t)) / (G (w+t) * G (1-(w+t))) +
          (G t * G (1-t)) / (G w * G (1-w)) := by field_simp
    _ = _ := by
      rw [hG t, hG (w+t), hG w]
      unfold sineRatio
      have hπ := pi_ne
      field_simp

/-- Both ratios for the split beta models, including the cancellation
of arbitrary nonzero, side-independent factors from each face. -/
theorem scaledRatios {G : ℂ → ℂ} (hG : Reflection G) {k : ℂ}
    (hk : Nonresonant k) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * Jplus G (w₃ k) (p k) ≠ 0 ∧ b * Jplus G (w₂ k) (p k) ≠ 0 ∧
    a * Jminus G (w₃ k) (p k) / (a * Jplus G (w₃ k) (p k)) = 2 * cos (π * k) ∧
    b * Jminus G (w₂ k) (p k) / (b * Jplus G (w₂ k) (p k)) = -cot (π * k) := by
  have h₂ : sin (π * (w₂ k + p k)) ≠ 0 := by rw [sine_w₂p]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨d₃, r₃⟩ := betaReduction hG (sine_w₃_ne hk) (sine_p_ne hk) (sine_w₃p_ne hk)
  obtain ⟨d₂, r₂⟩ := betaReduction hG (sine_w₂_ne hk) (sine_p_ne hk) h₂
  refine ⟨mul_ne_zero ha d₃, mul_ne_zero hb d₂, ?_, ?_⟩
  · rw [mul_div_mul_left _ _ ha, r₃, sineRatio₃ hk]
  · rw [mul_div_mul_left _ _ hb, r₂, sineRatio₂ hk]

end Cue.Mellin
