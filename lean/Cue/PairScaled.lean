import Cue.PairSmooth

/-!
# Smooth scaling of the pair chart

Take (b,z,Q) = ρ (y,v,d). The inner chart uses d = 1. On the outer
chart y² + v² = 1 and d = Q/ρ. We factor out ρ exactly and exhibit
a smooth extension of the quotient through ρ = 0.
-/

noncomputable section
namespace Cue.PairScaled

open Complex PairChart PairSmooth Filter
open scoped Topology ContDiff

def root (σ ρ y : ℝ) : ℂ := Real.sqrt (1 + σ * (ρ*y))
def wave (γ ρ v d : ℝ) : ℂ := unit (ρ * center γ v d)
def radial (σ ρ y : ℝ) : ℂ := (σ:ℂ) * y * (root σ ρ y + 1)⁻¹
def phase (γ ρ v d : ℝ) : ℂ :=
  (center γ v d : ℂ) * I * dslope exp 0 (ρ * ((center γ v d : ℂ)*I))
def step (σ γ ρ y v d : ℝ) : ℂ := radial σ ρ y - phase γ ρ v d
def separation (ρ d : ℝ) : ℂ :=
  -2 * ((2*d/3 : ℝ):ℂ) * ((dslope (sum 0) 0 (ρ * (2*d/3)) : ℝ) : ℂ)

def scaled (σ γ ρ y v d : ℝ) : ℂ :=
  2 * step σ γ ρ y v d + wave γ ρ v d * separation ρ d +
  (ρ * (step σ γ ρ y v d)^2 + root σ ρ y * wave γ ρ v d * separation ρ d) *
    (root σ ρ y - unit γ)⁻¹

private theorem step_eq {σ ρ y : ℝ} (h : 0 ≤ 1 + σ * (ρ*y)) (γ v d : ℝ) :
    root σ ρ y - wave γ ρ v d = (ρ:ℂ) * step σ γ ρ y v d := by
  have hn : root σ ρ y + 1 ≠ 0 := by
    unfold root
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have he : root σ ρ y - 1 = (ρ:ℂ) * radial σ ρ y := by
    unfold radial
    field_simp
    have h₂ : root σ ρ y ^ 2 = 1 + σ * ((ρ:ℂ)*y) := by
      rw [root, ← ofReal_pow, Real.sq_sqrt h]
      push_cast
      rfl
    linear_combination h₂
  have hp : wave γ ρ v d - 1 = (ρ:ℂ) * phase γ ρ v d := by
    have hx := sub_smul_dslope exp 0 ((ρ:ℂ) * ((center γ v d:ℂ)*I))
    rw [sub_zero, smul_eq_mul, exp_zero] at hx
    rw [wave, unit_exp, ofReal_mul, mul_assoc, ← hx, phase, mul_assoc]
  rw [step]
  linear_combination he - hp

private theorem separation_eq (ρ d : ℝ) :
    pairGap (ρ*d) = (ρ:ℂ) * separation ρ d := by
  have hx := sub_smul_dslope (sum 0) 0 (ρ*(2*d/3))
  have h₀ : sum 0 0 = 1 := by simpa using cosine 0
  rw [sub_zero, smul_eq_mul, h₀] at hx
  rw [pairGap, show 2*(ρ*d)/3 = ρ*(2*d/3) by ring, ← ofReal_one, ← ofReal_sub,
    ← neg_sub, ← hx, separation]
  push_cast
  ring

theorem factor {σ ρ y : ℝ} (h : 0 ≤ 1 + σ * (ρ*y)) (γ v d : ℝ) :
    reduced σ γ (ρ*y) (ρ*v) (ρ*d) = (ρ:ℂ) * scaled σ γ ρ y v d := by
  have hc : center γ (ρ*v) (ρ*d) = ρ * center γ v d := by unfold center; ring
  simp only [reduced, pairProduct, hc, separation_eq, scaled]
  change 2 * (root σ ρ y - wave γ ρ v d) + wave γ ρ v d * ((ρ:ℂ) * separation ρ d) +
      ((root σ ρ y - wave γ ρ v d)^2 +
        root σ ρ y * wave γ ρ v d * ((ρ:ℂ) * separation ρ d)) *
        (root σ ρ y - unit γ)⁻¹ = _
  rw [step_eq h]
  ring

theorem boundary {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) (σ y v d : ℝ) :
    scaled σ γ 0 y v d = (d:ℂ) + σ*y + v*I := by
  have hw : wave γ 0 v d = 1 := by simp [wave, unit_exp]
  have hr : root σ 0 y = 1 := by simp [root]
  have hs : separation 0 d = 2*(d:ℂ)/3 := by
    rw [separation, zero_mul, dslope_zero]
    push_cast
    ring
  have hp : phase γ 0 v d = (center γ v d:ℂ) * I := by
    simp [phase, dslope_same, (hasDerivAt_exp 0).deriv]
  have hx := re_add_im ((1 - unit γ)⁻¹)
  rw [inv_re_eq hγ] at hx
  simp only [scaled, step, radial, hp, hs, hr, hw, center]
  push_cast at *
  linear_combination -(2*(d:ℂ)/3) * hx

theorem inner_model {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) (σ y v : ℝ) :
    scaled σ γ 0 y v 1 = model σ y v := by
  simp [boundary hγ, model]

abbrev Space := ℝ × ℝ × ℝ × ℝ

@[local fun_prop] private theorem cast_smooth (r : ℝ) : ContDiffAt ℝ ∞ Complex.ofReal r :=
  ofRealCLM.contDiff.contDiffAt

private theorem exp_slope :
    ContDiffAt ℝ ∞ (dslope exp 0) 0 := by
  obtain ⟨p,hp⟩ := (differentiable_exp (𝕜 := ℂ)).analyticAt 0
  exact hp.has_fpower_series_dslope_fslope.analyticAt.restrictScalars.contDiffAt

/-- Joint smoothness including all the direction variables at each
point on the exceptional face. -/
theorem smooth {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) (σ y v d : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Space => scaled σ γ x.1 x.2.1 x.2.2.1 x.2.2.2) (0,y,v,d) := by
  let p : Space := (0,y,v,d)
  have hr : ContDiffAt ℝ ∞ (fun x : Space => root σ x.1 x.2.1) p := by
    unfold root
    fun_prop (disch := simp [p])
  have hr₁ : root σ p.1 p.2.1 = 1 := by simp [root,p]
  have hw : ContDiffAt ℝ ∞ (fun x : Space => wave γ x.1 x.2.2.1 x.2.2.2) p := by
    unfold wave unit ZeroLocus.x center
    fun_prop
  have hs : ContDiffAt ℝ ∞ (fun x : Space => separation x.1 x.2.2.2) p := by
    have hq : ContDiffAt ℝ ∞ (fun x : Space => x.1 * (2*x.2.2.2/3)) p := by fun_prop
    have hds : ContDiffAt ℝ ∞ (dslope (sum 0) 0) (p.1 * (2*p.2.2.2/3)) := by
      simpa [p] using smooth_slope
    have hc := (cast_smooth _).comp p (hds.comp p hq)
    simp only [Function.comp_def] at hc
    unfold separation
    fun_prop
  have hu : ContDiffAt ℝ ∞ (fun x : Space => radial σ x.1 x.2.1) p := by
    have hn : root σ p.1 p.2.1 + 1 ≠ 0 := by rw [hr₁]; norm_num
    exact (ContDiffAt.mul contDiffAt_const (by fun_prop : ContDiffAt ℝ ∞
      (fun x : Space => (x.2.1:ℂ)) p)).mul ((hr.add contDiffAt_const).inv hn)
  have he : ContDiffAt ℝ ∞ (fun x : Space => phase γ x.1 x.2.2.1 x.2.2.2) p := by
    have hc : ContDiffAt ℝ ∞ (fun x : Space =>
        (center γ x.2.2.1 x.2.2.2 : ℂ)*I) p := by unfold center; fun_prop
    have hp : ContDiffAt ℝ ∞ (dslope exp 0) ((p.1:ℂ)*(center γ p.2.2.1 p.2.2.2 * I)) := by
      simpa [p] using exp_slope
    exact hc.mul (hp.comp p ((by fun_prop : ContDiffAt ℝ ∞ (fun x : Space => (x.1:ℂ)) p).mul hc))
  have hn : root σ p.1 p.2.1 - unit γ ≠ 0 := by rw [hr₁]; exact sub_ne_zero.mpr hγ
  have hstep := hu.sub he
  have hx : ContDiffAt ℝ ∞ (fun x : Space => (x.1:ℂ)) p := by fun_prop
  exact ((contDiffAt_const.mul hstep).add (hw.mul hs)).add
    (((hx.mul (hstep.pow 2)).add ((hr.mul hw).mul hs)).mul
      ((hr.sub contDiffAt_const).inv hn))

open Physical PairWeight ZeroLocus

/-- The whole physical pair density in scaled coordinates. The global
Weyl normalizing constant and any localization cutoffs are omitted.
The sum combines both signs of the half gap and divides by dq/dt. -/
theorem density_formula (k : ℂ) {σ ρ y v d γ a t : ℝ}
    (ht : 0 < t) (hr : 0 ≤ 1 + σ*(ρ*y)) (h : root σ ρ y ≠ unit γ)
    (hz : z a t γ = ρ*v) (hq : q t = ρ*d) :
    let r := Real.sqrt (1 + σ*(ρ*y))
    (density k r a t γ + density k r a (-t) γ) / ((deriv q t : ℝ):ℂ) =
      ((coeff * Real.sqrt (ρ*d) : ℝ):ℂ) * weight k σ γ (ρ*y) (ρ*v) (ρ*d) *
        (((ρ^2 : ℝ):ℂ)^k * ((‖scaled σ γ ρ y v d‖^2:ℝ):ℂ)^k) := by
  intro r
  have hg : (r:ℂ) ≠ unit γ := h
  obtain ⟨hf, hw⟩ := exact_chart k σ γ (ρ*y) a t
  rw [hz,hq,factor hr] at hf
  rw [hz,hq] at hw
  rw [transformed hg a ht, hq, ← hw, ← hf, norm_mul, mul_pow, norm_real,
    Real.norm_eq_abs, sq_abs, ofReal_mul (ρ^2),
    mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _)]

/-- Exactly the pair coincidences (including their triple intersection)
give zeros of the physical derivative at s = 1. -/
theorem wall (a : Angles) :
    deriv (Λ a) 1 = 0 ↔
      ((1:ℂ) = unit a.1 ∧ (1:ℂ) = unit a.2.1) ∨
      ((1:ℂ) = unit a.1 ∧ (1:ℂ) = unit a.2.2) ∨
      ((1:ℂ) = unit a.2.1 ∧ (1:ℂ) = unit a.2.2) := by
  rw [← norm_eq_zero, deriv_norm, norm_eq_zero, (cubic_deriv _ _).deriv]
  have he : 3*(1:ℂ)^2 - 2*1*e₁ (0,a) + e₂ (0,a) =
      (1-unit a.1) * (1-unit a.2.1) + (1-unit a.1) * (1-unit a.2.2) +
        (1-unit a.2.1) * (1-unit a.2.2) := by
    simp only [e₁,e₂,x₁,x₂,x₃,unit]
    ring
  rw [he]
  by_cases h₁ : (1:ℂ) = unit a.1
  · simp [← h₁, sub_eq_zero, mul_eq_zero]
    tauto
  by_cases h₂ : (1:ℂ) = unit a.2.1
  · simp [← h₂, sub_eq_zero, h₁, mul_eq_zero]
  by_cases h₃ : (1:ℂ) = unit a.2.2
  · simp [← h₃, sub_eq_zero, h₁, h₂, mul_eq_zero]
  simp only [h₁,h₂,h₃,false_and,or_self,iff_false]
  intro hsum
  have hu : (1-unit a.1)⁻¹ + (1-unit a.2.1)⁻¹ + (1-unit a.2.2)⁻¹ = 0 := by
    field_simp [sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂, sub_ne_zero.mpr h₃]
    linear_combination hsum
  have hh := congrArg Complex.re hu
  rw [add_re, add_re, inv_re_eq h₁, inv_re_eq h₂, inv_re_eq h₃, zero_re] at hh
  norm_num at hh
end Cue.PairScaled
