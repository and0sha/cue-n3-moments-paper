import Cue.Physical
import Cue.Cone

/-!
Pointwise Cayley coordinates of the physical Weyl density at the triple
coincidence. All identities of squared moduli hold at zeros as well.
-/
noncomputable section
namespace Cue.CayleyWeyl
open Complex ZeroLocus Physical

def θ (x : ℝ) := 2 * Real.arctan x
def den (x : ℝ) : ℂ := 1 - x * I
def c (x : ℝ) : ℂ := (1 + x * I) / den x

theorem den_norm (x : ℝ) : ‖den x‖ ^ 2 = 1 + x ^ 2 := by
  rw [Complex.sq_norm]
  simp [den, normSq_apply, pow_two]

theorem den_ne (x : ℝ) : den x ≠ 0 := by
  intro h
  have := den_norm x
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at this
  nlinarith

theorem cayley (u : ℝ) : x 0 (θ u) = c u := by
  rw [c, eq_div_iff (den_ne _)]
  have hn : Real.sqrt (1+u^2) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1+u^2 by positivity)
  apply Complex.ext
  all_goals
    simp only [x, θ, den, ofReal_zero, zero_div, zero_add, add_re, mul_re, mul_im,
      add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.sin_two_mul, Real.cos_two_mul,
      Real.cos_arctan, Real.sin_arctan]
    field_simp
    nlinarith

theorem jacobian (x : ℝ) : HasDerivAt θ (2 / (1 + x^2)) x := by
  apply ((Real.hasDerivAt_arctan x).const_mul 2).congr_deriv
  ring

def Q (η e₁ e₂ e₃ : ℝ) : ℂ := ⟨3*η^2 - (1+2*η)*e₂, 3*e₃ - η*(2+η)*e₁⟩

theorem polynomial (r u v w : ℝ) (hr : r + 1 ≠ 0) :
    deriv (cubic (θ u, θ v, θ w)) r * (den u * den v * den w) =
      (r + 1 : ℂ)^2 * Q ((r-1)/(r+1)) (u+v+w) (u*v+u*w+v*w) (u*v*w) := by
  have hn : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast hr
  rw [(cubic_deriv _ _).deriv, ← re_add_im (Q _ _ _ _)]
  simp only [Q, e₁, e₂, x₁, x₂, x₃, cayley, c]
  push_cast
  field_simp [den_ne]
  unfold den
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

theorem derivative_sq (r u v w : ℝ) (hr : r + 1 ≠ 0) :
    ‖deriv (Λ (θ u, θ v, θ w)) r‖^2 * ((1+u^2)*(1+v^2)*(1+w^2)) =
      (r + 1)^4 * ‖Q ((r-1)/(r+1)) (u+v+w) (u*v+u*w+v*w) (u*v*w)‖^2 := by
  rw [deriv_norm, ← den_norm, ← den_norm, ← den_norm, ← mul_pow, ← mul_pow,
    ← norm_mul, ← norm_mul, ← mul_pow, ← norm_mul, polynomial _ _ _ _ hr,
    norm_mul, norm_pow, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem gap (u v : ℝ) : ‖c u - c v‖^2 * ((1+u^2)*(1+v^2)) = 4 * (u-v)^2 := by
  have h : (c u - c v) * (den u * den v) = 2 * ((u-v : ℝ) : ℂ) * I := by
    unfold c
    push_cast
    field_simp [den_ne]
    unfold den
    ring
  rw [← den_norm, ← den_norm, ← mul_pow, ← norm_mul, ← mul_pow, ← norm_mul, h]
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  norm_num

theorem density (u v w : ℝ) :
    ‖Δ (0,θ u,θ v,θ w)‖^2 * ((1+u^2)*(1+v^2)*(1+w^2))^2 =
      64 * ((u-v)*(u-w)*(v-w))^2 := by
  simp only [Δ, x₁, x₂, x₃, cayley, norm_mul, mul_pow]
  calc
    _ = (‖c u - c v‖^2 * ((1+u^2)*(1+v^2))) *
      (‖c u - c w‖^2 * ((1+u^2)*(1+w^2))) *
      (‖c v - c w‖^2 * ((1+v^2)*(1+w^2))) := by ring
    _ = _ := by rw [gap, gap, gap]; ring

/-- Write s = R / √3. The sine signs fix a convenient order of the roots. -/
def X (a s φ : ℝ) := a + 2 * s * Real.cos φ
def Y (a s φ : ℝ) := a - s * Real.cos φ + Real.sqrt 3 * s * Real.sin φ
def Z (a s φ : ℝ) := a - s * Real.cos φ - Real.sqrt 3 * s * Real.sin φ

open Real in
theorem polar (a s φ : ℝ) :
    let u := X a s φ
    let v := Y a s φ
    let w := Z a s φ
    u+v+w = 3*a ∧
    u*v+u*w+v*w = 3*a^2 - 3*s^2 ∧
    u*v*w = a^3 - 3*a*s^2 + 2*s^3*Real.cos (3*φ) ∧
    ((u-v)*(u-w)*(v-w))^2 = 108*s^6*Real.sin (3*φ)^2 := by
  dsimp only [X, Y, Z]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have htr := Real.sin_sq_add_cos_sq φ
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination -(s * Real.sin φ)^2 * hs - 3*s^2*htr
  · rw [Real.cos_three_mul]
    linear_combination -(a + 2*s*Real.cos φ) * (s*Real.sin φ)^2 * hs -
      (3*a*s^2 + 6*s^3*Real.cos φ)*htr
  · have hv : (X a s φ - Y a s φ)*(X a s φ - Z a s φ)*(Y a s φ - Z a s φ) =
        6*Real.sqrt 3 * s^3 * Real.sin (3*φ) := by
      unfold X Y Z
      rw [Real.sin_three_mul]
      linear_combination -2*Real.sqrt 3*(s*Real.sin φ)^3 * hs +
        18*Real.sqrt 3*s^3*Real.sin φ*htr
    unfold X Y Z at hv
    rw [hv]
    linear_combination 36*s^6*Real.sin (3*φ)^2 * hs

theorem polar_Q (a s φ η : ℝ) :
    let u := X a s φ
    let v := Y a s φ
    let w := Z a s φ
    Q η (u+v+w) (u*v+u*w+v*w) (u*v*w) =
      Q η (3*a) (3*a^2-3*s^2) (a^3-3*a*s^2+2*s^3*Real.cos (3*φ)) := by
  obtain ⟨h, h', h'', _⟩ := polar a s φ
  dsimp only
  rw [h,h',h'']

end Cue.CayleyWeyl
