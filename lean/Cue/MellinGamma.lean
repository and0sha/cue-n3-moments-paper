import Cue.Mellin
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Explicit gamma factors for the two scaled faces

The model amplitudes are the right-hand sides of the residue
computations in Section 4.3. This file verifies their ratios for every
nonresonant complex parameter. Identifying these expressions with the
Haar integral's Frobenius coefficients requires the analytic arguments
in the manuscript.
-/

noncomputable section
namespace Cue.Mellin

open Complex Cue.Cone
open scoped Real

/-- On the domain of ordinary convergence this convention agrees
with the beta integral in Mathlib. -/
theorem beta_eq_integral {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    beta Gamma x y = betaIntegral x y :=
  (Complex.betaIntegral_eq_Gamma_mul_div x y hx hy).symm

/-- The one-dimensional integral over the scaled transverse coordinate
contributes this beta function on both sides. -/
def transverse (k : ℂ) := beta Gamma (1 / 2) (-k - 1 / 2)

/-- Continued angular factor at the pole corresponding to 3k + 5. -/
def angularFactor (k : ℂ) :=
  (2 : ℂ) ^ (-k - 2) * beta Gamma (-k - 5 / 2) (3 / 2)

/-- Common multiplier before the split Mellin model at the radial face. -/
def radialFactor (k : ℂ) :=
  (1 / 2 : ℂ) * (4 : ℂ) ^ w₃ k * D k * (6 : ℂ) ^ (2 * k + 1) *
    transverse k * angularFactor k

/-- Common multiplier from the three pair charts and the cone at the
angular face. The Weyl normalization K is shared with Cue.Cone. -/
def pairFactor (k : ℂ) :=
  K * transverse k * (2 : ℂ) ^ (2 * k + 5) * beta Gamma (k + 5 / 2) (1 / 2)

private theorem half_ne : Gamma (1 / 2) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by norm_num)

private theorem transverse_ne {k : ℂ} (hk : Nonresonant k) : transverse k ≠ 0 := by
  unfold transverse beta
  refine div_ne_zero (mul_ne_zero half_ne (Gamma_ne_zero ?_)) (Gamma_ne_zero ?_)
  · intro n h
    apply hk.1 (4 * (n : ℤ) - 2)
    push_cast
    linear_combination -4 * h
  · intro n h
    apply hk.1 (4 * (n : ℤ))
    push_cast
    linear_combination -4 * h

private theorem angularFactor_ne {k : ℂ} (hk : Nonresonant k) :
    angularFactor k ≠ 0 := by
  unfold angularFactor beta
  refine mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))) ?_
  refine div_ne_zero (mul_ne_zero (Gamma_ne_zero ?_)
    (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero ?_)
  · intro n h
    apply hk.1 (4 * (n : ℤ) - 10)
    push_cast
    linear_combination -4 * h
  · intro n h
    apply hk.1 (4 * (n : ℤ) - 4)
    push_cast
    linear_combination -4 * h

theorem radialFactor_ne {k : ℂ} (hk : Nonresonant k) : radialFactor k ≠ 0 := by
  have hd : D k ≠ 0 := by
    unfold D
    refine div_ne_zero (mul_ne_zero (mul_ne_zero
      (cpow_ne_zero_iff.mpr (.inl (by norm_num))) (by norm_num))
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')) ?_
    exact pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold radialFactor
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (.inl (by norm_num)))) hd)
    (cpow_ne_zero_iff.mpr (.inl (by norm_num)))) (transverse_ne hk))
    (angularFactor_ne hk)

theorem pairFactor_ne {k : ℂ} (hk : Nonresonant k) : pairFactor k ≠ 0 := by
  have hK : K ≠ 0 := by
    unfold K
    refine div_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ?_))
      (mul_ne_zero (by norm_num) (pow_ne_zero _
        (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))))
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold pairFactor beta
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hK (transverse_ne hk))
    (cpow_ne_zero_iff.mpr (.inl (by norm_num)))) ?_
  refine div_ne_zero (mul_ne_zero (Gamma_ne_zero ?_) half_ne) (Gamma_ne_zero ?_)
  · intro n h
    apply hk.1 (-4 * (n : ℤ) - 10)
    push_cast
    linear_combination 4 * h
  · intro n h
    apply hk.1 (-4 * (n : ℤ) - 12)
    push_cast
    linear_combination 4 * h

/-- Both scaled ratios in (4.5), using Euler reflection as a theorem,
with no denominator assumptions beyond nonresonance. -/
theorem gammaRatios {k : ℂ} (hk : Nonresonant k) :
    radialFactor k * Jplus Gamma (w₃ k) (p k) ≠ 0 ∧
    pairFactor k * Jplus Gamma (w₂ k) (p k) ≠ 0 ∧
    radialFactor k * Jminus Gamma (w₃ k) (p k) /
        (radialFactor k * Jplus Gamma (w₃ k) (p k)) = 2 * cos (π * k) ∧
    pairFactor k * Jminus Gamma (w₂ k) (p k) /
        (pairFactor k * Jplus Gamma (w₂ k) (p k)) = -cot (π * k) :=
  scaledRatios (G := Gamma) Gamma_mul_Gamma_one_sub hk
    (radialFactor_ne hk) (pairFactor_ne hk)

/-- Absolute exterior normalization in Proposition 4.4, as an identity
of the gamma expressions. No evaluation of a divergent integral occurs. -/
theorem pairExterior (k : ℂ) :
    pairFactor k * Jplus Gamma (w₂ k) (p k) =
      (((2 / 3 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (2 : ℂ) ^ (2 * k + 5) /
        (4 * (π : ℂ) ^ 3) * beta Gamma (k + 5 / 2) (1 / 2) *
        beta Gamma (1 / 2) (-k - 1 / 2) * beta Gamma (3 / 2) (-2 * k - 5 / 2) := by
  unfold pairFactor K transverse Jplus
  rw [show 1 - w₂ k - p k = 3 / 2 by unfold w₂ p; ring]
  have hswap (a b : ℂ) : beta Gamma a b = beta Gamma b a := by
    unfold beta
    rw [mul_comm, add_comm]
  rw [hswap (w₂ k) (3 / 2)]
  unfold w₂
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Gamma is meromorphic, by the entire reciprocal proved in Mathlib. -/
private theorem gamma_meromorphic : Meromorphic Gamma := by
  intro x
  apply MeromorphicAt.inv_iff.mp
  exact (differentiable_one_div_Gamma.analyticAt x).meromorphicAt

/-- Arbitrary analytic changes of the two arguments in the beta quotient. -/
theorem beta_meromorphic {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Meromorphic (fun k => beta Gamma (f k) (g k)) := by
  intro x
  have ha := (gamma_meromorphic (f x)).comp_analyticAt (hf.analyticAt x)
  have hb := (gamma_meromorphic (g x)).comp_analyticAt (hg.analyticAt x)
  have hc := (gamma_meromorphic ((f + g) x)).comp_analyticAt ((hf.add hg).analyticAt x)
  exact (ha.mul hb).div hc

/-- As functions of the Mellin parameter, both split models continue
meromorphically to the whole plane. -/
theorem split_meromorphic (k : ℂ) :
    Meromorphic (fun w => Jplus Gamma w (p k)) ∧
    Meromorphic (fun w => Jminus Gamma w (p k)) := by
  have h₁ : Differentiable ℂ (fun w : ℂ => w) := differentiable_id
  have h₂ : Differentiable ℂ (fun w : ℂ => 1 - w - p k) := by fun_prop
  have h₃ := differentiable_const (𝕜 := ℂ) (E := ℂ) (p k)
  exact ⟨beta_meromorphic h₁ h₂, (beta_meromorphic h₁ h₃).add (beta_meromorphic h₂ h₃)⟩

/-- Agreement with the split beta integrals in the nonempty common strip.
This begins after the substitutions in the y-integrals in Section 4.3. -/
theorem split_original {k w : ℂ} (hk : -1 < k.re) (hw : 0 < w.re)
    (ht : w.re < -2 * k.re - 1) :
    Jplus Gamma w (p k) = betaIntegral w (1 - w - p k) ∧
    Jminus Gamma w (p k) = betaIntegral w (p k) + betaIntegral (1 - w - p k) (p k) := by
  have hp : 0 < (p k).re := by unfold p; norm_num; linarith
  have hq : 0 < (1 - w - p k).re := by unfold p; norm_num; linarith
  exact ⟨beta_eq_integral hw hq, congrArg₂ (· + ·) (beta_eq_integral hw hp)
    (beta_eq_integral hq hp)⟩

/-- The angular beta factor is meromorphic on all of the parameter plane. -/
theorem angular_meromorphic : Meromorphic angularFactor := by
  have hpow : Differentiable ℂ (fun k : ℂ => (2 : ℂ) ^ (-k - 2)) :=
    fun _ => DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
  have hb := beta_meromorphic (f := fun k : ℂ => -k - 5 / 2)
    (g := fun _ => (3 / 2 : ℂ)) (by fun_prop) (by fun_prop)
  exact fun x => (hpow.analyticAt x).meromorphicAt.mul (hb x)

/-- Agreement with the original integral on its convergence half-plane.
Together with angular_meromorphic this certifies the continuation used
at the w₃ face. In particular it avoids assigning a divergent integral
its continued value by definition. -/
theorem angular_original {k : ℂ} (hk : k.re < -5 / 2) :
    (∫ v : ℝ in 0..2, (v : ℂ) ^ (-k - 7 / 2) * (2 - (v : ℂ)) ^ (1 / 2 : ℂ)) =
      angularFactor k := by
  have hu : 0 < (-k - 5 / 2).re := by norm_num; linarith
  have hv : 0 < (3 / 2 : ℂ).re := by norm_num
  have h := betaIntegral_scaled (-k - 5 / 2) (3 / 2) (a := 2) (by norm_num)
  rw [ofReal_ofNat, show -k - 5 / 2 - 1 = -k - 7 / 2 by ring,
    show (3 / 2 : ℂ) - 1 = 1 / 2 by ring,
    show -k - 5 / 2 + 3 / 2 - 1 = -k - 2 by ring] at h
  unfold angularFactor
  rw [beta_eq_integral hu hv]
  exact h

end Cue.Mellin
