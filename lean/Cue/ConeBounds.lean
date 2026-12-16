import Cue.TripleCone

/-!
# Explicit uniform estimates on the triple cone

The box is uniform in the entire angular interval 0 ≤ v ≤ 2.
The outer estimate holds for the unadjusted radial variable as well.
-/
noncomputable section
namespace Cue.ConeBounds

open Cue.TripleCone Real Set Filter
open scoped ContDiff Topology

variable {a b σ z v q ρ : ℝ}

theorem box (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hb : |b| ≤ 1/4) (hz : |z| ≤ 1/4) :
    1/2 ≤ denom σ a b ∧ T σ a b z ∈ Icc (2:ℝ) 4 := by
  have ht : |a*b| ≤ 1/48 * (1/4:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have h : 1/2 ≤ denom σ a b := by
    rw [denom]
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hd : 0 < denom σ a b := by linarith
  have hu : b^2 ≤ (1/4:ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hl : -(1:ℝ) ≤ (z-3*b^2) / denom σ a b :=
    (le_div_iff₀ hd).mpr (by linarith [(abs_le.mp hz).1])
  have hr : (z-3*b^2) / denom σ a b ≤ 1 :=
    (div_le_iff₀ hd).mpr (by linarith [(abs_le.mp hz).2, sq_nonneg b])
  rw [T]
  exact ⟨h,by constructor <;> linarith⟩

private theorem root_range {u : ℝ} (hu : u ∈ Icc (2:ℝ) 4) :
    0 < root u ∧ root u ≤ 2 := by
  have h : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  refine ⟨div_pos (sqrt_pos.mpr h) (sqrt_pos.mpr (by norm_num)), ?_⟩
  nlinarith [root_sq h.le, hu.2]

theorem slope_bound {x y : ℝ} (hx : x ∈ Icc (2:ℝ) 4)
    (hy : y ∈ Icc (2:ℝ) 4) (hv : v ∈ Icc (0:ℝ) 2) :
    |slope x y v| ≤ 4 := by
  obtain ⟨h,hu⟩ := root_range hx
  obtain ⟨h',hu'⟩ := root_range hy
  have hp : 0 < 3*(root x+root y) := by positivity
  have hd : |1-v| ≤ 1 := abs_le.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hn : 0 ≤ root x^2 + root x*root y + root y^2 := by positivity
  unfold TripleCone.slope
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_one, abs_div, abs_mul, abs_mul, abs_of_pos hp,
    abs_of_nonneg hn, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hq : root x^2 + root x*root y + root y^2 ≤ 4*(root x+root y) := by
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add hu hu') (add_pos h h').le,
      mul_pos h h']
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    hq hn (by norm_num)
  have := (div_le_iff₀ hp).mpr (show 2*|1-v| * (root x^2+root x*root y+root y^2) ≤
      3*(3*(root x+root y)) by linarith)
  linarith

private theorem slope_denom {x y : ℝ} (hx : x ∈ Icc (2:ℝ) 4)
    (hy : y ∈ Icc (2:ℝ) 4) (hv : v ∈ Icc (0:ℝ) 2)
    (hd : 1/2 ≤ denom σ a b) :
    |3 * slope x y v / denom σ a b| ≤ 24 := by
  have h : 0 < denom σ a b := by linarith
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3), abs_of_pos h, div_le_iff₀ h]
  linarith [slope_bound hx hy hv]

theorem errors (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hb : |b| ≤ 1/4) (hz : |z| ≤ 1/4) :
    |B σ a v b| ≤ 13 ∧ |W σ a v b z| ≤ 24 := by
  obtain ⟨hd,h₀⟩ := box hs ha hb (show |(0:ℝ)| ≤ 1/4 by norm_num)
  refine ⟨?_, slope_denom (box hs ha hb hz).2 h₀ hv hd⟩
  have he := slope_denom h₀ (show (3:ℝ) ∈ Icc (2:ℝ) 4 by constructor <;> norm_num) hv hd
  rw [B, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := abs_add_le (1:ℝ) (3*slope (T σ a b 0) 3 v / denom σ a b)
  rw [abs_one] at hh
  linarith

theorem adjustment (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hb : |b| ≤ 1/4) :
    |adjust σ a v b - b| ≤ 13 * |a| * b^2 := by
  have h := (errors hs ha hv hb (show |(0:ℝ)| ≤ 1/4 by norm_num)).1
  have hσ : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [adjust, add_sub_cancel_left, abs_mul, abs_mul, abs_mul, hσ, one_mul,
    abs_of_nonneg (sq_nonneg b)]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg a) (sq_nonneg b))]

theorem adjustment_range (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) (1/4)) :
    b/2 ≤ adjust σ a v b ∧ adjust σ a v b ≤ 2*b := by
  have hu : |b| ≤ 1/4 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have h := abs_le.mp (adjustment hs ha hv hu)
  have hh := mul_le_mul_of_nonneg_right ha (sq_nonneg b)
  have h' : b^2 ≤ (1/4)*b := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hb.2 hb.1
  constructor <;> linarith [hb.1]

private theorem lower (hs : σ = 1 ∨ σ = -1)
    {x m : ℝ} (hx : b/2 ≤ x) (hm : |m| ≤ 1)
    (hq : 0 ≤ q) (hc : 4*q ≤ ρ) (hr : ρ ≤ b + |z|) :
    ρ/4 ≤ ‖(⟨z, -6*(σ*x+q) + m*z⟩ : ℂ)‖ := by
  let w : ℂ := ⟨z, -6*(σ*x+q) + m*z⟩
  have h₁ : |z| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h₂ : |-6*(σ*x+q) + m*z| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hn : |m*z| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg z) hm
  change ρ/4 ≤ ‖w‖
  rcases hs with rfl | rfl <;>
    linarith [(abs_le.mp hn).1,(abs_le.mp hn).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]

theorem outer (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) (1/4))
    (hz : |z| ≤ 1/4) (hq : 0 ≤ q) (hc : 4*q ≤ √(b^2+z^2)) :
    √(b^2+z^2)/4 ≤ ‖G σ a v b z q‖ := by
  have hu : |b| ≤ 1/4 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have hm : |a * W σ a v b z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha (errors hs ha hv hu hz).2 (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hr : √(b^2+z^2) ≤ b + |z| := by
    rw [sqrt_le_iff]
    refine ⟨add_nonneg hb.1 (abs_nonneg z), ?_⟩
    nlinarith [mul_nonneg hb.1 (abs_nonneg z), sq_abs z]
  rw [G, show a*z*W σ a v b z = (a * W σ a v b z)*z by ring]
  exact lower hs (adjustment_range hs ha hv hb).1 hm hq hc hr

/-- Real and imaginary parts of G/ρ after putting b₀=ρu, z=ρt, q=ρξ.
This extension to ρ=0 uses no division by ρ. -/
def direction (σ a v ρ ξ u t : ℝ) :=
  -6*(σ*(u + σ*a*ρ*u^2 * B σ a v (ρ*u))+ξ) + a*t*W σ a v (ρ*u) (ρ*t)

def normalized (σ a v ρ ξ u t : ℝ) : ℂ := ⟨t, direction σ a v ρ ξ u t⟩

theorem rescale (σ a v ρ ξ u t : ℝ) :
    G σ a v (ρ*u) (ρ*t) (ρ*ξ) = (ρ : ℂ) * normalized σ a v ρ ξ u t := by
  apply Complex.ext <;> simp [G, adjust, normalized, direction]
  ring

variable {ξ u t : ℝ}

private theorem coords (hr : ρ ∈ Icc (0:ℝ) (1/4))
    (hu : 0 ≤ u) (ht : u^2+t^2 = 1) :
    ρ*u ∈ Icc (0:ℝ) (1/4) ∧ |ρ*t| ≤ 1/4 ∧ 1 ≤ u+|t| := by
  have hu' : u ≤ 1 := by nlinarith [sq_nonneg t]
  have ht' : |t| ≤ 1 := by nlinarith [sq_nonneg u,sq_abs t]
  have ht₀ : |ρ*t| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 ht').trans hr.2
  refine ⟨⟨mul_nonneg hr.1 hu, (mul_le_of_le_one_right hr.1 hu').trans hr.2⟩, ht₀, ?_⟩
  nlinarith [sq_abs t, mul_nonneg hu (abs_nonneg t), abs_nonneg t]

/-- Uniform positive lower bound extends to the full closed face. -/
theorem uniform (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hr : ρ ∈ Icc (0:ℝ) (1/4))
    (hξ : ξ ∈ Icc (0:ℝ) (1/4)) (hu : 0 ≤ u) (ht : u^2+t^2 = 1) :
    1/4 ≤ ‖normalized σ a v ρ ξ u t‖ := by
  obtain ⟨hb,hz,h₁⟩ := coords hr hu ht
  have h₀ : |ρ*u| ≤ 1/4 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have hm : |a * W σ a v (ρ*u) (ρ*t)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha (errors hs ha hv h₀ hz).2 (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hx : u/2 ≤ u + σ*a*ρ*u^2 * B σ a v (ρ*u) := by
    rcases hr.1.eq_or_lt with h|h
    · subst ρ
      simp
      linarith
    · apply le_of_mul_le_mul_left _ h
      convert (adjustment_range hs ha hv hb).1 using 1
      · ring
      · unfold adjust; ring
  rw [normalized, direction,
    show a*t*W σ a v (ρ*u) (ρ*t) = (a * W σ a v (ρ*u) (ρ*t))*t by ring]
  exact lower hs hx hm hξ.1 (by linarith [hξ.2]) h₁

def power (σ a v ρ ξ u t : ℝ) (k : ℂ) :=
  ((‖normalized σ a v ρ ξ u t‖^2 : ℝ) : ℂ)^k

theorem power_scale (σ a v ρ ξ u t : ℝ) (k : ℂ) :
    ((‖G σ a v (ρ*u) (ρ*t) (ρ*ξ)‖^2 : ℝ) : ℂ)^k =
      (((ρ^2:ℝ) : ℂ)^k) * power σ a v ρ ξ u t k := by
  rw [rescale, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _)]
  rfl

section Smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {A V R X U H : P → ℝ}

theorem smooth_direction (hA : ContDiffAt ℝ ∞ A p) (hV : ContDiffAt ℝ ∞ V p)
    (hR : ContDiffAt ℝ ∞ R p) (hX : ContDiffAt ℝ ∞ X p)
    (hU : ContDiffAt ℝ ∞ U p) (hH : ContDiffAt ℝ ∞ H p)
    (hs : σ = 1 ∨ σ = -1) (ha : |A p| ≤ 1/48)
    (hr : R p ∈ Icc (0:ℝ) (1/4)) (hu : 0 ≤ U p) (ht : U p^2+H p^2 = 1) :
    ContDiffAt ℝ ∞
      (fun x => direction σ (A x) (V x) (R x) (X x) (U x) (H x)) p := by
  obtain ⟨hb,hz,_⟩ := coords hr hu ht
  have h₀ : |R p*U p| ≤ 1/4 := by rw [abs_of_nonneg hb.1]; exact hb.2
  obtain ⟨hd,hw⟩ := box hs ha h₀ hz
  have hT := (box hs ha h₀ (show |(0:ℝ)| ≤ 1/4 by norm_num)).2
  have hb' := smooth_B (σ := σ) hA hV (hR.mul hU) (by dsimp; linarith)
    (by linarith [hT.1])
  have hw' := smooth_W (σ := σ) hA hV (hR.mul hU) (hR.mul hH) (by dsimp; linarith)
    (by linarith [hw.1]) (by linarith [hT.1])
  exact (contDiffAt_const.mul ((contDiffAt_const.mul (hU.add
    ((((contDiffAt_const.mul hA).mul hR).mul (hU.pow 2)).mul hb'))).add hX)).add
      ((hA.mul hH).mul hw')

theorem smooth_power (k : ℂ) (hA : ContDiffAt ℝ ∞ A p) (hV : ContDiffAt ℝ ∞ V p)
    (hR : ContDiffAt ℝ ∞ R p) (hX : ContDiffAt ℝ ∞ X p)
    (hU : ContDiffAt ℝ ∞ U p) (hH : ContDiffAt ℝ ∞ H p)
    (hs : σ = 1 ∨ σ = -1) (ha : |A p| ≤ 1/48) (hv : V p ∈ Icc (0:ℝ) 2)
    (hr : R p ∈ Icc (0:ℝ) (1/4)) (hξ : X p ∈ Icc (0:ℝ) (1/4))
    (hu : 0 ≤ U p) (ht : U p^2+H p^2 = 1) :
    ContDiffAt ℝ ∞ (fun x => power σ (A x) (V x) (R x) (X x) (U x) (H x) k) p := by
  let f (x : P) := ‖normalized σ (A x) (V x) (R x) (X x) (U x) (H x)‖^2
  have hD := smooth_direction hA hV hR hX hU hH hs ha hr hu ht
  have hf : ContDiffAt ℝ ∞ f p := by
    unfold f normalized
    simp_rw [Complex.sq_norm, Complex.normSq_apply]
    exact (hH.mul hH).add (hD.mul hD)
  have h : 0 < f p := sq_pos_of_pos (lt_of_lt_of_le (by norm_num)
    (uniform hs ha hv hr hξ hu ht))
  have hd : DifferentiableOn ℂ (fun z : ℂ => z^k) Complex.slitPlane :=
    fun z hz => ((differentiableAt_id.cpow_const hz)).differentiableWithinAt
  have hg : ContDiffAt ℂ ∞ (fun z : ℂ => z^k) (f p : ℂ) :=
    (hd.analyticAt (Complex.isOpen_slitPlane.mem_nhds
      (Complex.ofReal_mem_slitPlane.mpr h))).contDiffAt
  exact (hg.restrict_scalars ℝ).comp p (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)

end Smooth

end Cue.ConeBounds
