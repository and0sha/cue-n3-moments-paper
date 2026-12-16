import Cue.FiniteTest

/-!
# Uniform finite order on compact parameter sets

A finite-order operator in physical tests, multiplied by smooth
coefficients and exponential twists in the parameter, has one order
and constant on each compact parameter set. The bound also holds
after the transpose operations and parameter shifts.
-/
noncomputable section
namespace Cue.UniformTest

open Set ShiftTests FiniteTest
open scoped ContDiff

inductive UJet : ((ℝ → ℂ) → ℂ → ℝ → ℂ) → Prop
  | fixed {P} (h : Jet P) : UJet (fun φ _ => P φ)
  | add {P Q} (h : UJet P) (h' : UJet Q) : UJet (fun φ k t => P φ k t + Q φ k t)
  | mul {P} (h : UJet P) {f} (hf : Good f) : UJet (fun φ k t => f k t * P φ k t)
  | congr {P Q} (h : UJet P) (he : ∀ φ, ContDiff ℝ ∞ φ → P φ = Q φ) : UJet Q

variable {P Q : (ℝ → ℂ) → ℂ → ℝ → ℂ} {φ : ℝ → ℂ}

theorem UJet.jet (h : UJet P) (k : ℂ) : Jet (fun φ => P φ k) := by
  induction h with
  | fixed h => exact h
  | add _ _ a b => exact a.add b
  | mul _ hf a => exact a.mul (hf.radial k)
  | congr _ he a =>
    apply a.congr
    intro φ hφ
    exact congrFun (he φ hφ) k

theorem UJet.good (h : UJet P) (hφ : ContDiff ℝ ∞ φ) : Good (P φ) := by
  induction h with
  | fixed h => exact .rad (h.smooth hφ)
  | add _ _ a b => exact a.add b
  | mul _ hf a => exact hf.mul a
  | congr _ he a => rw [← he φ hφ]; exact a

theorem UJet.sub (h : UJet P) (h' : UJet Q) :
    UJet (fun φ k t => P φ k t - Q φ k t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add (h'.mul (Good.rad (b := fun _ => (-1:ℂ)) contDiff_const))

theorem UJet.sum (n : ℕ) {f : ℕ → (ℝ → ℂ) → ℂ → ℝ → ℂ} (h : ∀ i, UJet (f i)) :
    UJet (fun φ k t => ∑ i ∈ Finset.range n, f i φ k t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .fixed Jet.zero
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

theorem UJet.initial :
    UJet (fun φ k t => Complex.exp (-2*k*(t:ℂ)) * WeylSub.pull φ t) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      -((6 * (2 * (Real.pi:ℂ))^3)⁻¹) * (Real.exp (-t) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp contDiff_id.neg))
  have hp : Jet WeylSub.pull := by
    simpa only [iteratedDeriv_zero, WeylSub.pull] using (Jet.term 0).mul hs
  exact (UJet.fixed hp).mul (Good.twist (a := fun k => -2*k)
    (differentiable_const _ |>.mul differentiable_id))

private theorem reindex {F : ℂ → ℝ → ℂ} {g : ℂ → ℂ} (h : Good F)
    (hg : Differentiable ℂ g) : Good (fun k => F (g k)) := by
  induction h with
  | par h => exact .par (h.comp hg)
  | rad h => exact .rad h
  | twist h => exact .twist (h.comp hg)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem UJet.param (h : UJet P) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    UJet (fun φ k => P φ (g k)) := by
  induction h with
  | fixed h => exact .fixed h
  | add _ _ a b => exact a.add b
  | mul _ hf a => exact a.mul (reindex hf hg)
  | congr _ he a =>
    apply a.congr
    intro φ hφ
    funext k
    exact congrFun (he φ hφ) _

theorem UJet.down (h : UJet P) : UJet (fun φ k => P φ (k-1)) :=
  h.param (differentiable_id.sub_const 1)

theorem UJet.up (h : UJet P) : UJet (fun φ k => P φ (k+1)) :=
  h.param (differentiable_id.add_const 1)

theorem UJet.der (h : UJet P) : UJet (fun φ k => deriv (P φ k)) := by
  induction h with
  | fixed h => exact .fixed h.der
  | @add P Q h h' a b =>
    apply (a.add b).congr
    intro φ hφ
    funext k t
    exact (deriv_add ((contDiff_infty_iff_deriv.mp ((h.jet k).smooth hφ)).1 t)
      ((contDiff_infty_iff_deriv.mp ((h'.jet k).smooth hφ)).1 t)).symm
  | @mul P h f hf a =>
    apply ((h.mul hf.der).add (a.mul hf)).congr
    intro φ hφ
    funext k t
    exact (deriv_mul ((contDiff_infty_iff_deriv.mp (hf.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp ((h.jet k).smooth hφ)).1 t)).symm
  | congr _ he a =>
    apply a.congr
    intro φ hφ
    rw [he φ hφ]

theorem UJet.iter (h : UJet P) (j : ℕ) :
    UJet (fun φ k => iteratedDeriv j (P φ k)) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => simp only [iteratedDeriv_succ]; exact ih.der

variable {K : Set ℂ} {l r : ℝ}

theorem UJet.bound (h : UJet P) (a b : ℝ) (hK : IsCompact K) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → ∀ M : ℝ, 0 ≤ M →
    (∀ j ≤ N, ∀ t ∈ Icc a b, ‖iteratedDeriv j φ (Real.exp (-t))‖ ≤ M) →
    ∀ k ∈ K, ∀ t ∈ Icc a b, ‖P φ k t‖ ≤ C*M := by
  induction h with
  | fixed h =>
    obtain ⟨n,c,hc,hP⟩ := h.bound a b
    exact ⟨n,c,hc,fun φ hφ M hM hm _ _ => hP φ hφ M hM hm⟩
  | @add P Q _ _ hP hQ =>
    obtain ⟨m,c,hc,h⟩ := hP
    obtain ⟨n,d,hd,h'⟩ := hQ
    refine ⟨max m n,c+d,add_nonneg hc hd,?_⟩
    intro φ hφ M hM hm k hk t ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (h φ hφ M hM (fun j hj => hm j (hj.trans (le_max_left _ _))) k hk t ht)
      (h' φ hφ M hM (fun j hj => hm j (hj.trans (le_max_right _ _))) k hk t ht))
  | @mul P _ f hf hP =>
    obtain ⟨n,c,hc,h⟩ := hP
    obtain ⟨d,hd⟩ := (hK.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
      hf.joint.continuousOn
    have hd' : 0 ≤ max d 0 := le_max_right _ _
    refine ⟨n,max d 0*c,mul_nonneg hd' hc,?_⟩
    intro φ hφ M hM hm k hk t ht
    rw [norm_mul, mul_assoc]
    exact mul_le_mul ((hd (k,t) ⟨hk,ht⟩).trans (le_max_left _ _)) (h φ hφ M hM hm k hk t ht)
      (norm_nonneg _) hd'
  | congr _ he hP =>
    obtain ⟨n,c,hc,h⟩ := hP
    refine ⟨n,c,hc,?_⟩
    intro φ hφ
    rw [← he φ hφ]
    exact h φ hφ

/-- The differential order and bound are independent of k on K. -/
theorem UJet.integral_bound (h : UJet P) (hl : 0 < l) (hlr : l ≤ r)
    (hK : IsCompact K) (f : ℂ → ℝ → ℂ)
    (hf : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2)
      (K ×ˢ Icc (-Real.log r) (-Real.log l))) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → ∀ M : ℝ, 0 ≤ M →
    (∀ j ≤ N, ∀ s ∈ Icc l r, ‖iteratedDeriv j φ s‖ ≤ M) →
    ∀ k ∈ K, ‖∫ t in (-Real.log r)..(-Real.log l), f k t * P φ k t‖ ≤ C*M := by
  let a := -Real.log r
  let b := -Real.log l
  have hab : a ≤ b := neg_le_neg (Real.log_le_log hl hlr)
  obtain ⟨n,c,hc,hP⟩ := h.bound a b hK
  obtain ⟨d,hd⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hd' : 0 ≤ max d 0 := le_max_right _ _
  refine ⟨n,max d 0*c*|b-a|,by positivity,?_⟩
  intro φ hφ M hM hm k hk
  have hu := hP φ hφ M hM (fun j hj t ht => hm j hj _ (in_interval hl hlr ht))
  rw [mul_right_comm (max d 0*c),mul_assoc (max d 0)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
  rw [norm_mul]
  exact mul_le_mul ((hd (k,t) ⟨hk,ht'⟩).trans (le_max_left _ _))
    (hu k hk t ht') (norm_nonneg _) hd'

end Cue.UniformTest
