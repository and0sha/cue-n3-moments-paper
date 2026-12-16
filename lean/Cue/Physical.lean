import Cue.Haar
import Cue.Euler

/-!
# From the angular characteristic polynomial to the normalized moment

Here t = log u and s = exp(-t). We differentiate the literal product
in the eigenangle convention of (1.1), including its unit factor, and
identify the integrands of both the weak and ordinary Weyl formulas.
-/

noncomputable section
namespace Cue.Physical

open Complex ZeroLocus Torus MeasureTheory
open scoped ComplexConjugate

/-- The monic cubic with the three prescribed eigenvalues. -/
def cubic (a : Angles) (z : ℂ) :=
  (z - x₁ (0,a)) * (z - x₂ (0,a)) * (z - x₃ (0,a))

/-- The product defining Λ₃ in the convention of the manuscript. -/
def Λ (a : Angles) (z : ℂ) :=
  (1 - z * conj (x₁ (0,a))) * (1 - z * conj (x₂ (0,a))) * (1 - z * conj (x₃ (0,a)))

private theorem unit_x (θ : ℝ) : x 0 θ * conj (x 0 θ) = 1 := by
  rw [x_conj]
  simp

private theorem norm_x (θ : ℝ) : ‖x 0 θ‖ = 1 := by
  simp [x, norm_exp]

theorem cubic_deriv (a : Angles) (z : ℂ) :
    HasDerivAt (cubic a) (3*z^2 - 2*z*e₁ (0,a) + e₂ (0,a)) z := by
  have h (v : ℂ) := (hasDerivAt_id' z).sub_const v
  convert ((h (x₁ (0,a))).fun_mul (h (x₂ (0,a)))).fun_mul (h (x₃ (0,a))) using 1
  unfold e₁ e₂
  ring

theorem lambda_eq (a : Angles) :
    Λ a = fun z => -conj (e₃ (0,a)) * cubic a z := by
  have hx (θ : ℝ) (z : ℂ) :
      1 - z * conj (x 0 θ) = -conj (x 0 θ) * (z - x 0 θ) := by
    linear_combination -unit_x θ
  funext z
  simp only [Λ, e₃, cubic, x₁, x₂, x₃, map_mul, hx]
  ring

theorem lambda_deriv (a : Angles) (z : ℂ) :
    HasDerivAt (Λ a) (-conj (e₃ (0,a)) * (3*z^2 - 2*z*e₁ (0,a) + e₂ (0,a))) z := by
  rw [lambda_eq]
  exact (cubic_deriv a z).const_mul _

theorem deriv_norm (a : Angles) (z : ℂ) :
    ‖deriv (Λ a) z‖ = ‖deriv (cubic a) z‖ := by
  rw [(lambda_deriv a z).deriv, (cubic_deriv a z).deriv, norm_mul, norm_neg, norm_conj]
  simp only [e₃, x₁, x₂, x₃, norm_mul, norm_x, one_mul]

theorem scaled_cubic (t : ℝ) (a : Angles) :
    A (t,a) = (Real.exp t : ℂ) * deriv (cubic a) (Real.exp (-t/2) : ℂ) := by
  have hh : exp (t : ℂ) = exp ((t : ℂ)/2) ^ 2 := by
    rw [pow_two, ← exp_add, add_halves]
  rw [(cubic_deriv _ _).deriv, ofReal_exp, hh, ofReal_exp, ofReal_div, ofReal_neg,
    ofReal_ofNat, neg_div, Complex.exp_neg]
  simp only [A, e₁, e₂, x₁, x₂, x₃, x_scale t]
  field_simp [exp_ne_zero]

/-- Weak power base after s = exp(-t), including the entire critical locus. -/
theorem weak_base (p : Point) :
    ‖A p‖ ^ 2 * Real.exp (-2 * p.1) =
      ‖deriv (Λ p.2) (Real.sqrt (Real.exp (-p.1)) : ℂ)‖ ^ 2 := by
  rcases p with ⟨t,a⟩
  simp only [scaled_cubic, norm_mul, Complex.norm_of_nonneg (Real.exp_pos t).le,
    deriv_norm, ← Real.exp_half]
  rw [show -2 * t = -(t+t) by ring, Real.exp_neg, Real.exp_add]
  field_simp [Real.exp_ne_zero]

/-- Angular definition of the ungauged moment with the Weyl density.
The integral here uses Mathlib's Bochner integral convention. -/
def original (k : ℂ) (s : ℝ) : ℂ :=
  (6 * (2 * (Real.pi : ℂ))^3)⁻¹ *
    ∫ a in cube, ((‖deriv (Λ a) (Real.sqrt s : ℂ)‖ ^ 2 : ℝ) : ℂ)^k *
      ((‖Δ (0,a)‖^2 : ℝ) : ℂ)

private theorem scaled_power (k : ℂ) (t : ℝ) (a : Angles) :
    ((‖A (t,a)‖^2 : ℝ) : ℂ)^k =
    (Real.exp t : ℂ)^(2*k) * ((‖deriv (Λ a) (Real.sqrt (Real.exp (-t)) : ℂ)‖^2 : ℝ) : ℂ)^k := by
  have he : ((Real.exp t ^ 2 : ℝ) : ℂ)^k = (Real.exp t : ℂ)^(2*k) := by
    rw [pow_two, ← Real.exp_add,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, ← ofReal_log (Real.exp_pos _).le,
      Real.log_exp, Real.log_exp, ofReal_add]
    congr 1
    ring
  rw [scaled_cubic, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ofReal_mul, mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _),
    he, ← Real.exp_half, deriv_norm]

/-- The normalization is a pointwise identity, hence also holds for
totalized integrals. It does not assert convergence for every k. -/
theorem moment_eq (k : ℂ) (t : ℝ) :
    Haar.moment t k = (9 : ℂ)^(-k) * (Real.exp t : ℂ)^(2*k) * original k (Real.exp (-t)) := by
  unfold Haar.moment Haar.powerIntegral original
  simp only [scaled_power k t, mul_assoc]
  rw [integral_const_mul]
  ring

/-- The gauge of (3.1), evaluated on the positive real axis only. -/
theorem moment_gauge (k : ℂ) (t : ℝ) :
    Haar.moment t k = Euler.gauge k (fun s => original k s.re) (Real.exp t : ℂ) := by
  rw [moment_eq, Euler.gauge, ← ofReal_inv, ofReal_re, Real.exp_neg]

/-- The original angular integrand is absolutely integrable for Re k > 0
and for every parameter outside the unit circle. -/
theorem original_integrable {k : ℂ} {t : ℝ} (h : 0 < k.re ∨ t < 0) :
    IntegrableOn (fun a =>
      ((‖deriv (Λ a) (Real.sqrt (Real.exp (-t)) : ℂ)‖ ^ 2 : ℝ) : ℂ)^k *
      ((‖Δ (0,a)‖^2 : ℝ) : ℂ)) cube := by
  have hP : Continuous (fun a : Angles => ‖A (t,a)‖^2 * Real.exp (-2*t)) :=
    (((smooth_A (n := 0)).continuous.comp
      (continuous_const.prodMk continuous_id)).norm.pow _).mul continuous_const
  have hW : Continuous (fun a : Angles => ((‖Δ (0,a)‖^2 : ℝ) : ℂ)) :=
    continuous_ofReal.comp (((smooth_Δ (n := 0)).continuous.comp
      (continuous_const.prodMk continuous_id)).norm.pow _)
  have he (a : Angles) : ‖deriv (Λ a) (Real.sqrt (Real.exp (-t)) : ℂ)‖^2 =
      ‖A (t,a)‖^2 * Real.exp (-2*t) := (weak_base (t,a)).symm
  simp only [he]
  apply ContinuousOn.integrableOn_compact cube_compact
  apply Continuous.continuousOn
  refine Continuous.mul (continuous_iff_continuousAt.mpr fun a => ?_) hW
  have hp : 0 < k.re ∨ ‖A (t,a)‖^2 * Real.exp (-2*t) ≠ 0 :=
    h.imp_right fun ht => mul_ne_zero
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (A_ne ht))) (Real.exp_pos _).ne'
  exact (continuousAt_ofReal_cpow_const _ _ hp).comp
    (f := fun a : Angles => ‖A (t,a)‖^2 * Real.exp (-2*t)) hP.continuousAt

/-- Substituting the actual derivative in the joint weak integral. -/
theorem weak_eq (a b : ℝ) (φ : ℝ → ℂ) (k : ℂ) :
    Haar.weak a b φ k =
      ∫ p in Set.Icc a b ×ˢ cube,
        ((‖deriv (Λ p.2) (Real.sqrt (Real.exp (-p.1)) : ℂ)‖^2 : ℝ) : ℂ)^k *
        (φ (Real.exp (-p.1)) * (Real.exp (-p.1) : ℂ) *
          ((‖Δ (0,p.2)‖^2 : ℝ) : ℂ) / (6 * (2 * (Real.pi:ℂ))^3)) := by
  simp only [Haar.weak, Haar.powerIntegral, weak_base]

end Cue.Physical
