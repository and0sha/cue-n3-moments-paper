import Cue.MellinGamma

/-!
# The unscaled face and all three connection ratios

For the term of degree 4k + 9 the sign of the side occurs only in the
imaginary coordinate of the frozen modulus. A single function of this
weight can represent any combination of sign-independent integrations
and continuations. Its exterior value is supplied by (4.3).
-/

noncomputable section
namespace Cue.Mellin

open Complex Cue.Cone
open scoped Real

/-- Exterior value in (4.3). -/
def firstExterior (k : ℂ) :=
  (81 * (Real.sqrt 3 : ℂ) * (9 : ℂ) ^ k / (128 * (π : ℂ) ^ 2)) *
  ((2 * k + 5) * (2 * k + 7) / ((k + 1)^2 * (k + 2)^2 * (k + 3) * (k + 4))) *
  (Gamma (2 * k + 5)^2 / Gamma (4 * k + 10)) * tan (2 * π * k)

/-- At nonresonant parameters neither the numerator nor the denominator
of the tangent vanishes. Lean defines division by zero to be zero. -/
theorem tangent_ne {k : ℂ} (hk : Nonresonant k) : tan (2 * π * k) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := tan_eq_zero_iff.mp h
  apply hk.1 n
  apply mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero : (π : ℂ) ≠ 0)
  linear_combination -2 * hn

theorem firstExterior_ne {k : ℂ} (hk : Nonresonant k) : firstExterior k ≠ 0 := by
  have h₁ (n : ℕ) : k + n ≠ 0 := by
    intro h
    apply hk.1 (-4 * (n : ℤ))
    push_cast
    linear_combination 4 * h
  have h₂ (n : ℕ) : 2 * k + n ≠ 0 := by
    intro h
    apply hk.1 (-2 * (n : ℤ))
    push_cast
    linear_combination 2 * h
  have g₂ : Gamma (2 * k + 5) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    apply hk.1 (-2 * (n : ℤ) - 10)
    push_cast
    linear_combination 2 * h
  have g₄ : Gamma (4 * k + 10) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    apply hk.1 (-(n : ℤ) - 10)
    push_cast
    linear_combination h
  have hrat : (2 * k + 5) * (2 * k + 7) /
      ((k + 1)^2 * (k + 2)^2 * (k + 3) * (k + 4)) ≠ 0 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using
      div_ne_zero (mul_ne_zero (h₂ 5) (h₂ 7))
        (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (pow_ne_zero 2 (h₁ 1)) (pow_ne_zero 2 (h₁ 2))) (h₁ 3)) (h₁ 4))
  unfold firstExterior
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hrat)
    (div_ne_zero (pow_ne_zero 2 g₂) g₄)) (tangent_ne hk)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
    (cpow_ne_zero_iff.mpr (.inl (by norm_num))))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Frozen modulus to the power 2k. This covers both the scaled
polynomial at the triple point and the cone model at a = 0. -/
def frozen (k : ℂ) (σ x y : ℝ) :=
  ((‖(x : ℂ) + ((σ * y : ℝ) : ℂ) * I‖^2 : ℝ) : ℂ) ^ k

theorem frozen_normsq (k : ℂ) (σ x y : ℝ) :
    frozen k σ x y = ((x^2 + (σ * y)^2 : ℝ) : ℂ) ^ k := by
  rw [frozen, Complex.sq_norm, normSq_apply]
  simp only [add_re, ofReal_re, mul_I_re,
    ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add, sq]

theorem frozen_invariant (k : ℂ) : frozen k (-1) = frozen k 1 := by
  funext x y
  rw [frozen_normsq, frozen_normsq, show x^2 + (-1 * y)^2 = x^2 + (1 * y)^2 by ring]

/-- A shared operation on the frozen weight preserves side independence.
Only its normalization on the exterior side is required. -/
theorem firstRatio {k : ℂ} (hk : Nonresonant k)
    (T : (ℝ → ℝ → ℂ) → ℂ) (hT : T (frozen k 1) = firstExterior k) :
    T (frozen k (-1)) / T (frozen k 1) = 1 := by
  rw [frozen_invariant, hT, div_self (firstExterior_ne hk)]

/-- All three ratios of (4.5) for the residue models. The hypotheses
give neither ratios nor any values of the interior amplitudes. -/
theorem modelRatios {k : ℂ} (hk : Nonresonant k)
    (T : (ℝ → ℝ → ℂ) → ℂ) (hT : T (frozen k 1) = firstExterior k) :
    T (frozen k (-1)) / T (frozen k 1) = 1 ∧
    radialFactor k * Jminus Gamma (w₃ k) (p k) /
        (radialFactor k * Jplus Gamma (w₃ k) (p k)) = 2 * cos (π * k) ∧
    pairFactor k * Jminus Gamma (w₂ k) (p k) /
        (pairFactor k * Jplus Gamma (w₂ k) (p k)) = -cot (π * k) :=
  ⟨firstRatio hk T hT, (gammaRatios hk).2.2⟩

/-- The three explicit identifications needed on each side. The
coefficient function is indexed by the Frobenius exponent. -/
structure ResidueData (k : ℂ) (T : (ℝ → ℝ → ℂ) → ℂ)
    (left right : ℂ → ℂ) : Prop where
  exterior_value : T (frozen k 1) = firstExterior k
  left_unscaled : left (4 * k + 9) = T (frozen k (-1))
  right_unscaled : right (4 * k + 9) = T (frozen k 1)
  left_radial : left (3 * k + 5) = radialFactor k * Jminus Gamma (w₃ k) (p k)
  right_radial : right (3 * k + 5) = radialFactor k * Jplus Gamma (w₃ k) (p k)
  left_pair : left (2 * k + 5 / 2) = pairFactor k * Jminus Gamma (w₂ k) (p k)
  right_pair : right (2 * k + 5 / 2) = pairFactor k * Jplus Gamma (w₂ k) (p k)

/-- Conditional application to (4.5). Identifying the Frobenius
coefficients with the local residues is the remaining analytic input. -/
theorem connectionRatios {k : ℂ} (hk : Nonresonant k)
    {T : (ℝ → ℝ → ℂ) → ℂ} {left right : ℂ → ℂ}
    (h : ResidueData k T left right) :
    left (4 * k + 9) / right (4 * k + 9) = 1 ∧
    left (3 * k + 5) / right (3 * k + 5) = 2 * cos (π * k) ∧
    left (2 * k + 5 / 2) / right (2 * k + 5 / 2) = -cot (π * k) := by
  rw [h.left_unscaled, h.right_unscaled, h.left_radial, h.right_radial, h.left_pair, h.right_pair]
  exact modelRatios hk T h.exterior_value

end Cue.Mellin
