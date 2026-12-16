import Cue.CayleyWeyl
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact coordinates at the triple cone of §4.3

Use a divided difference of E expressed by square roots. This formula
extends to the diagonal and yields the exact smooth errors, without
assuming a Taylor estimate for Q. The variable b below denotes b₀ in
the manuscript, before the small radial adjustment.
-/
noncomputable section
namespace Cue.TripleCone

open Cue.CayleyWeyl Cue.Cone Real Filter
open scoped Topology ContDiff

def root (t : ℝ) := √t / √3

theorem root_sq {t : ℝ} (h : 0 ≤ t) : (root t)^2 = t/3 := by
  rw [root, div_pow, sq_sqrt h, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem root_three : root 3 = 1 :=
  div_self (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne'

theorem E_eq {t : ℝ} (v : ℝ) (h : 0 ≤ t) :
    E t v = 1-t + 2 * (root t)^3 * (1-v) := by
  rw [E, Real.rpow_div_two_eq_sqrt _ h, show √t ^ (3:ℝ) = √t ^ (3:ℕ) by simp,
    root, div_pow, show √3 ^ (3:ℕ) = 3*√3 by rw [pow_succ, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]]
  ring

def slope (x y v : ℝ) :=
  -1 + 2 * (1-v) * (root x ^ 2 + root x * root y + root y ^ 2) /
    (3 * (root x + root y))

theorem slope_diag (v : ℝ) : slope 3 3 v = -v := by
  rw [slope, root_three]
  ring

private theorem root_pos {x : ℝ} (h : 0 < x) : 0 < root x :=
  div_pos (sqrt_pos.mpr h) (sqrt_pos.mpr (by norm_num))

theorem difference {x y : ℝ} (v : ℝ) (hx : 0 < x) (hy : 0 < y) :
    E x v - E y v = (x-y) * slope x y v := by
  have hn := (add_pos (root_pos hx) (root_pos hy)).ne'
  have h : x-y = 3 * (root x - root y) * (root x + root y) := by
    linear_combination -3*root_sq hx.le + 3*root_sq hy.le
  rw [E_eq v hx.le, E_eq v hy.le, slope]
  conv_rhs => rw [h]
  field_simp
  linear_combination -h

def denom (σ a b : ℝ) := 1 + 2*σ*a*b
def T (σ a b z : ℝ) := 3 + (z - 3*b^2) / denom σ a b
def B (σ a v b : ℝ) := (1 + 3*slope (T σ a b 0) 3 v / denom σ a b) / 2
def adjust (σ a v b : ℝ) := b + σ*a*b^2 * B σ a v b
def W (σ a v b z : ℝ) := 3 * slope (T σ a b z) (T σ a b 0) v / denom σ a b

def J (σ a v b z : ℝ) := 3*a*E (T σ a b z) v - 6*σ*b - 3*a*b^2

theorem tips (σ a v : ℝ) : adjust σ a v 0 = 0 ∧ W σ a v 0 0 = -3*v := by
  simp [adjust, W, T, denom, slope_diag]

/-- The Jacobian of the substitution z ↦ R² at fixed a and b. -/
theorem r2_deriv (σ a b z : ℝ) :
    HasDerivAt (fun x => a^2 * T σ a b x) (a^2 / denom σ a b) z := by
  apply (((((hasDerivAt_id' z).sub_const (3*b^2)).div_const
    (denom σ a b)).const_add 3).const_mul (a^2)).congr_deriv
  ring

variable {σ a b z : ℝ}

theorem chart (v : ℝ) (hs : σ^2 = 1) (hd : denom σ a b ≠ 0)
    (ht : 0 < T σ a b z) :
    Q (σ*a*b) (3*a) (3*a^2-3*(a*root (T σ a b z))^2)
      (a^3-3*a*(a*root (T σ a b z))^2+2*(a*root (T σ a b z))^3*(1-v)) =
      (a:ℂ)^2 * (⟨z, J σ a v b z⟩ : ℂ) := by
  have hc : (T σ a b z-3)*denom σ a b = z - 3*b^2 := by
    rw [T, add_sub_cancel_left, div_mul_cancel₀ _ hd]
  unfold denom at hc
  rw [mul_pow a (root _) 2, root_sq ht.le]
  apply Complex.ext
  all_goals simp only [Q, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ← Complex.ofReal_pow]
  · linear_combination 3*a^2*b^2*hs + a^2*hc
  · rw [J, E_eq v ht.le]
    linear_combination -3*a^3*b^2*hs

/-- Exact radial adjustment, including the mixed z term. -/
theorem normal_form (v : ℝ) (hs : σ^2 = 1)
    (ht : 0 < T σ a b z) (hu : 0 < T σ a b 0) :
    J σ a v b z = -6 * (σ * adjust σ a v b + a*v) + a*z*W σ a v b z := by
  have h₀ : E (T σ a b 0) v = -2*v - (3*b^2 / denom σ a b) *
      slope (T σ a b 0) 3 v := by
    have h := difference v hu (by norm_num : (0:ℝ)<3)
    rw [cone_value, show T σ a b 0 - 3 = -(3*b^2/denom σ a b) by
      rw [T, add_sub_cancel_left, zero_sub, neg_div]] at h
    linarith
  have h := difference v ht hu
  rw [h₀, show T σ a b z - T σ a b 0 = z / denom σ a b by unfold T; ring] at h
  have h' : σ * adjust σ a v b = σ*b + a*b^2 * B σ a v b := by
    unfold adjust
    linear_combination a*b^2*B σ a v b*hs
  rw [J, h', W, B]
  linear_combination 3*a*h

section Smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {n : WithTop ℕ∞}
  {A V X₁ X₂ : P → ℝ}

private theorem smooth_root (hx : ContDiffAt ℝ n X₁ p) (h : 0 < X₁ p) :
    ContDiffAt ℝ n (fun x => root (X₁ x)) p :=
  (hx.sqrt h.ne').div_const _

theorem smooth_slope (hx : ContDiffAt ℝ n X₁ p) (hy : ContDiffAt ℝ n X₂ p)
    (hv : ContDiffAt ℝ n V p) (h : 0 < X₁ p) (h' : 0 < X₂ p) :
    ContDiffAt ℝ n (fun x => slope (X₁ x) (X₂ x) (V x)) p := by
  have hf := smooth_root hx h
  have hg := smooth_root hy h'
  refine contDiffAt_const.add (ContDiffAt.div ?_ ?_
    (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (add_pos (root_pos h) (root_pos h')).ne'))
  · exact (contDiffAt_const.mul (contDiffAt_const.sub hv)).mul
      (((hf.pow 2).add (hf.mul hg)).add (hg.pow 2))
  · exact contDiffAt_const.mul (hf.add hg)

theorem smooth_T (ha : ContDiffAt ℝ n A p) (hb : ContDiffAt ℝ n X₁ p)
    (hz : ContDiffAt ℝ n X₂ p) (hd : denom σ (A p) (X₁ p) ≠ 0) :
    ContDiffAt ℝ n (fun x => T σ (A x) (X₁ x) (X₂ x)) p := by
  exact contDiffAt_const.add ((hz.sub (contDiffAt_const.mul (hb.pow 2))).div
    (contDiffAt_const.add ((contDiffAt_const.mul ha).mul hb)) hd)

theorem smooth_B (ha : ContDiffAt ℝ n A p) (hv : ContDiffAt ℝ n V p)
    (hb : ContDiffAt ℝ n X₁ p) (hd : denom σ (A p) (X₁ p) ≠ 0)
    (hu : 0 < T σ (A p) (X₁ p) 0) :
    ContDiffAt ℝ n (fun x => B σ (A x) (V x) (X₁ x)) p := by
  have h := smooth_slope (smooth_T ha hb (contDiffAt_const (c := (0:ℝ))) hd)
    (contDiffAt_const (c := (3:ℝ))) hv hu (by norm_num)
  exact (contDiffAt_const.add ((contDiffAt_const.mul h).div
    (contDiffAt_const.add ((contDiffAt_const.mul ha).mul hb)) hd)).div_const _

theorem smooth_W (ha : ContDiffAt ℝ n A p) (hv : ContDiffAt ℝ n V p)
    (hb : ContDiffAt ℝ n X₁ p) (hz : ContDiffAt ℝ n X₂ p)
    (hd : denom σ (A p) (X₁ p) ≠ 0)
    (ht : 0 < T σ (A p) (X₁ p) (X₂ p)) (hu : 0 < T σ (A p) (X₁ p) 0) :
    ContDiffAt ℝ n (fun x => W σ (A x) (V x) (X₁ x) (X₂ x)) p := by
  have h := smooth_slope (smooth_T ha hb hz hd)
    (smooth_T ha hb (contDiffAt_const (c := (0:ℝ))) hd) hv ht hu
  exact (contDiffAt_const.mul h).div
    (contDiffAt_const.add ((contDiffAt_const.mul ha).mul hb)) hd

end Smooth


theorem adjust_derivative (σ a v : ℝ) :
    HasDerivAt (adjust σ a v) 1 0 := by
  have hB : ContDiffAt ℝ 1 (B σ a v) 0 :=
    smooth_B contDiffAt_const contDiffAt_const contDiffAt_id
      (by simp [denom]) (by norm_num [T])
  have h := hB.differentiableAt one_ne_zero
  have hh := (hasDerivAt_id' (0:ℝ)).add
    ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (σ*a)).mul h.hasDerivAt)
  exact hh.congr_deriv (by norm_num)

/-- Original chart with a v allowed to vary independently as q. -/
def G (σ a v b z q : ℝ) : ℂ :=
  ⟨z, -6 * (σ * adjust σ a v b + q) + a*z*W σ a v b z⟩

/-- Pointwise formula from the derivative of Λ₃ to the local model.
No factor has been cancelled at a zero. -/
theorem physical {r : ℝ} (φ : ℝ) (hr : r+1 ≠ 0)
    (hη : (r-1)/(r+1) = σ*a*b) (hs : σ^2 = 1) (hd : denom σ a b ≠ 0)
    (ht : 0 < T σ a b z) (hu : 0 < T σ a b 0) :
    let s := a * root (T σ a b z)
    let u := X a s φ
    let v := Y a s φ
    let w := Z a s φ
    let d := 1-Real.cos (3*φ)
    ‖deriv (Physical.Λ (θ u, θ v, θ w)) r‖^2 * ((1+u^2)*(1+v^2)*(1+w^2)) =
      (r+1)^4 * a^4 * ‖G σ a d b z (a*d)‖^2 := by
  intro s u v w d
  have h := polar_Q a s φ (σ*a*b)
  change Q _ (u+v+w) (u*v+u*w+v*w) (u*v*w) = _ at h
  have he : Real.cos (3*φ) = 1-d := by unfold d; ring
  rw [derivative_sq r u v w hr, hη, h, he, chart d hs hd ht, normal_form d hs ht hu,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, G]
  ring

/-- Smooth extension of the rescaled imaginary part, using the original b₀. -/
def inside (σ a v q y t : ℝ) :=
  -6 * (σ * (y+σ*a*q*y^2 * B σ a v (q*y)) + 1) + a*t*W σ a v (q*y) (q*t)

theorem scale (σ a v q y t : ℝ) :
    G σ a v (q*y) (q*t) q = (q:ℂ) * (⟨t, inside σ a v q y t⟩ : ℂ) := by
  apply Complex.ext <;> simp [G, inside, adjust]
  ring

theorem at_zero (σ a v y t : ℝ) :
    inside σ a v 0 y t = -6*(σ*y+1)-3*a*v*t := by
  simp [inside, (tips σ a v).2]
  ring

theorem smooth_inside {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {A V H Y₁ T₁ : P → ℝ} (σ : ℝ)
    (ha : ContDiffAt ℝ ∞ A p) (hv : ContDiffAt ℝ ∞ V p)
    (hh : ContDiffAt ℝ ∞ H p) (hy : ContDiffAt ℝ ∞ Y₁ p)
    (ht : ContDiffAt ℝ ∞ T₁ p) (h : H p = 0) :
    ContDiffAt ℝ ∞ (fun x => inside σ (A x) (V x) (H x) (Y₁ x) (T₁ x)) p := by
  have hb := smooth_B (σ := σ) ha hv (hh.mul hy) (by simp [h,denom]) (by norm_num [h,T])
  have hw := smooth_W (σ := σ) ha hv (hh.mul hy) (hh.mul ht)
    (by simp [h,denom]) (by norm_num [h,T]) (by norm_num [h,T])
  unfold inside
  exact (contDiffAt_const.mul ((contDiffAt_const.mul (hy.add
    ((((contDiffAt_const.mul ha).mul hh).mul (hy.pow 2)).mul hb))).add
      contDiffAt_const)).add ((ha.mul ht).mul hw)

theorem limiting_model (σ a v y t : ℝ) :
    Tendsto (fun q : ℝ => G σ a v (q*y) (q*t) q / q) (𝓝[≠] 0)
      (𝓝 (⟨t, -6*(σ*y+1)-3*a*v*t⟩ : ℂ)) := by
  have hh : ContDiffAt ℝ ∞ (fun q => inside σ a v q y t) 0 :=
    smooth_inside σ contDiffAt_const contDiffAt_const contDiffAt_id
      contDiffAt_const contDiffAt_const rfl
  have hc : ContinuousAt (fun q => (⟨t, inside σ a v q y t⟩ : ℂ)) 0 := by
    have he (u : ℝ) : (⟨t,u⟩ : ℂ) = t + u * Complex.I := by apply Complex.ext <;> simp
    simp_rw [he]
    exact continuousAt_const.add
      ((Complex.continuous_ofReal.continuousAt.comp hh.continuousAt).mul continuousAt_const)
  rw [← at_zero]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 0)
  rw [scale, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hq)]

theorem simple (σ a v y t : ℝ) (hs : σ = 1 ∨ σ = -1) (hy : 0 ≤ y) :
    ((⟨t, inside σ a v 0 y t⟩ : ℂ) = 0 ↔ σ = -1 ∧ y = 1 ∧ t = 0) ∧
    |0 * deriv (fun t' => inside σ a v 0 y t') t -
      1 * deriv (fun y' => inside σ a v 0 y' t) y| = 6 := by
  have hy' : HasDerivAt (fun y' => inside σ a v 0 y' t) (-6*σ) y := by
    simp_rw [at_zero]
    apply (((((hasDerivAt_id' y).const_mul σ).add_const 1).const_mul (-6)).sub_const
      (3*a*v*t)).congr_deriv
    ring
  rw [hy'.deriv, at_zero]
  simpa only [Complex.ext_iff, Complex.zero_re, Complex.zero_im, zero_mul] using
    inner_zero σ a v y t hs hy

theorem frozen (σ a v y t : ℝ) (h : a=0 ∨ v=0) :
    ‖(⟨t, inside σ a v 0 y t⟩ : ℂ)‖^2 = t^2 + (6*(1+σ*y))^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, at_zero]
  rcases h with rfl | rfl <;> dsimp only <;> ring

end Cue.TripleCone
