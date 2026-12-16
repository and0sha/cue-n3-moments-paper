import Cue.ShiftTests
import Cue.WeylSub

/-!
# Finite-order estimates on transformed tests

At any fixed value of the complex parameter, the transpose steps
are differential operators in log-radius. Compact intervals suffice
for their seminorm bounds, even if they contain a critical value.
-/
noncomputable section
namespace Cue.FiniteTest
open Set
open scoped ContDiff

/-- Operators on smooth tests in the original radius. Agreement
on smooth inputs is sufficient, as is needed for the chain rule. -/
inductive Jet : ((ℝ → ℂ) → ℝ → ℂ) → Prop
  | term (j : ℕ) : Jet (fun φ t => iteratedDeriv j φ (Real.exp (-t)))
  | add {P Q} (h : Jet P) (h' : Jet Q) : Jet (fun φ t => P φ t + Q φ t)
  | mul {P} (h : Jet P) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
      Jet (fun φ t => f t * P φ t)
  | congr {P Q} (h : Jet P) (he : ∀ φ, ContDiff ℝ ∞ φ → P φ = Q φ) : Jet Q

variable {P Q : (ℝ → ℂ) → ℝ → ℂ} {φ ψ : ℝ → ℂ}

private theorem smooth_jet (h : ContDiff ℝ ∞ φ) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem smooth_exp : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t)) :=
  Real.contDiff_exp.comp contDiff_id.neg

theorem Jet.smooth (h : Jet P) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (P φ) := by
  induction h with
  | term j => exact (smooth_jet hφ j).comp smooth_exp
  | add _ _ a b => exact a.add b
  | mul _ hf a => exact hf.mul a
  | congr _ he a => rw [← he φ hφ]; exact a

theorem Jet.sub (h : Jet P) (h' : Jet Q) : Jet (fun φ t => P φ t - Q φ t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add (h'.mul (f := fun _ => (-1:ℂ)) contDiff_const)

theorem Jet.zero : Jet (fun _ _ => 0) := by
  simpa only [zero_mul] using (Jet.term 0).mul (f := fun _ => (0:ℂ)) contDiff_const

theorem Jet.sum (n : ℕ) {f : ℕ → (ℝ → ℂ) → ℝ → ℂ} (h : ∀ i, Jet (f i)) :
    Jet (fun φ t => ∑ i ∈ Finset.range n, f i φ t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Jet.zero
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

theorem Jet.finset {ι : Type*} (s : Finset ι) {f : ι → (ℝ → ℂ) → ℝ → ℂ}
    (h : ∀ i, Jet (f i)) : Jet (fun φ t => ∑ i ∈ s, f i φ t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jet.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Jet.initial (k : ℂ) :
    Jet (fun φ t => Complex.exp (-2*k*(t:ℂ)) * WeylSub.pull φ t) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (-2*k*(t:ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      -((6 * (2 * (Real.pi:ℂ))^3)⁻¹) * (Real.exp (-t) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp smooth_exp)
  simpa only [iteratedDeriv_zero, WeylSub.pull] using ((Jet.term 0).mul hs).mul he

theorem Jet.der (h : Jet P) : Jet (fun φ => deriv (P φ)) := by
  induction h with
  | term j =>
    have hs : ContDiff ℝ ∞ (fun t : ℝ => ((-Real.exp (-t) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp smooth_exp.neg
    apply ((Jet.term (j+1)).mul hs).congr
    intro φ hφ
    funext t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      apply (hasDerivAt_id' t).neg.exp.congr_deriv
      simp
    have hd := (contDiff_infty_iff_deriv.mp (smooth_jet hφ j)).1 (Real.exp (-t))
    simpa only [Function.comp_def,Complex.real_smul,iteratedDeriv_succ] using
      (hd.hasDerivAt.scomp t he).deriv.symm
  | @add P Q h h' a b =>
    apply (a.add b).congr
    intro φ hφ
    funext t
    exact (deriv_add ((contDiff_infty_iff_deriv.mp (h.smooth hφ)).1 t)
      ((contDiff_infty_iff_deriv.mp (h'.smooth hφ)).1 t)).symm
  | @mul P h f hf a =>
    apply ((h.mul (contDiff_infty_iff_deriv.mp hf).2).add (a.mul hf)).congr
    intro φ hφ
    funext t
    exact (deriv_mul ((contDiff_infty_iff_deriv.mp hf).1 t)
      ((contDiff_infty_iff_deriv.mp (h.smooth hφ)).1 t)).symm
  | congr _ he a =>
    apply a.congr
    intro φ hφ
    rw [he φ hφ]

theorem Jet.iter (h : Jet P) (j : ℕ) : Jet (fun φ => iteratedDeriv j (P φ)) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => simp only [iteratedDeriv_succ]; exact ih.der

theorem Jet.bound (h : Jet P) (a b : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → ∀ M : ℝ, 0 ≤ M →
    (∀ j ≤ N, ∀ t ∈ Icc a b, ‖iteratedDeriv j φ (Real.exp (-t))‖ ≤ M) →
    ∀ t ∈ Icc a b, ‖P φ t‖ ≤ C*M := by
  induction h with
  | term j =>
    refine ⟨j,1,zero_le_one,?_⟩
    intro φ _ M _ hm t ht
    rw [one_mul]
    exact hm j le_rfl t ht
  | @add P Q _ _ hP hQ =>
    obtain ⟨m,c,hc,h⟩ := hP
    obtain ⟨n,d,hd,h'⟩ := hQ
    refine ⟨max m n,c+d,add_nonneg hc hd,?_⟩
    intro φ hφ M hM hm t ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (h φ hφ M hM (fun j hj => hm j (hj.trans (le_max_left _ _))) t ht)
      (h' φ hφ M hM (fun j hj => hm j (hj.trans (le_max_right _ _))) t ht))
  | @mul P _ f hf hP =>
    obtain ⟨n,c,hc,h⟩ := hP
    obtain ⟨d,hd⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hd' : 0 ≤ max d 0 := le_max_right _ _
    refine ⟨n,max d 0*c,mul_nonneg hd' hc,?_⟩
    intro φ hφ M hM hm t ht
    rw [norm_mul, mul_assoc]
    exact mul_le_mul ((hd t ht).trans (le_max_left _ _)) (h φ hφ M hM hm t ht)
      (norm_nonneg _) hd'
  | congr _ he hP =>
    obtain ⟨n,c,hc,h⟩ := hP
    refine ⟨n,c,hc,?_⟩
    intro φ hφ
    rw [← he φ hφ]
    exact h φ hφ

private theorem order_le (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)

theorem Jet.additive (h : Jet P) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    P (fun t => φ t + ψ t) = fun t => P φ t + P ψ t := by
  induction h with
  | term j =>
    funext t
    exact iteratedDeriv_add (x := Real.exp (-t)) (hφ.of_le (order_le j)).contDiffAt
      (hψ.of_le (order_le j)).contDiffAt
  | add _ _ a b =>
    simp only [a,b]
    funext t
    ring
  | mul _ _ a =>
    simp only [a]
    funext t
    exact mul_add _ _ _
  | congr _ he a =>
    rw [← he _ (hφ.add hψ), ← he φ hφ, ← he ψ hψ]
    exact a

theorem Jet.scale (h : Jet P) (c : ℂ) (hφ : ContDiff ℝ ∞ φ) :
    P (fun t => c * φ t) = fun t => c * P φ t := by
  induction h with
  | term j =>
    funext t
    exact iteratedDeriv_const_mul_field (n := j) (x := Real.exp (-t)) c φ
  | add _ _ a b =>
    simp only [a,b]
    funext t
    exact (mul_add _ _ _).symm
  | mul _ _ a =>
    simp only [a]
    funext t
    exact mul_left_comm _ _ _
  | congr _ he a =>
    rw [← he _ (contDiff_const.mul hφ), ← he φ hφ]
    exact a

variable {l r : ℝ}

theorem in_interval (hl : 0 < l) (hlr : l ≤ r) {t : ℝ}
    (ht : t ∈ Icc (-Real.log r) (-Real.log l)) :
    Real.exp (-t) ∈ Icc l r := by
  have h₁ := Real.exp_le_exp.mpr (show Real.log l ≤ -t by linarith [ht.2])
  have h₂ := Real.exp_le_exp.mpr (show -t ≤ Real.log r by linarith [ht.1])
  rw [Real.exp_log hl] at h₁
  rw [Real.exp_log (hl.trans_le hlr)] at h₂
  exact ⟨h₁,h₂⟩

/-- Finite-order distribution bound for integrating against a continuous
density. The test seminorms are taken in the physical s coordinate. -/
theorem Jet.integral_bound (h : Jet P) (hl : 0 < l) (hlr : l ≤ r)
    (f : ℝ → ℂ) (hf : Continuous f) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → ∀ M : ℝ, 0 ≤ M →
    (∀ j ≤ N, ∀ s ∈ Icc l r, ‖iteratedDeriv j φ s‖ ≤ M) →
    ‖∫ t in (-Real.log r)..(-Real.log l), f t * P φ t‖ ≤ C*M := by
  let a := -Real.log r
  let b := -Real.log l
  have hab : a ≤ b := neg_le_neg (Real.log_le_log hl hlr)
  obtain ⟨n,c,hc,hP⟩ := h.bound a b
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  have hd' : 0 ≤ d := (norm_nonneg _).trans (hd a ⟨le_rfl,hab⟩)
  refine ⟨n,d*c*|b-a|,by positivity,?_⟩
  intro φ hφ M hM hm
  have hu := hP φ hφ M hM (fun j hj t ht => hm j hj _ (in_interval hl hlr ht))
  rw [mul_right_comm (d*c),mul_assoc d]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  rw [norm_mul]
  exact mul_le_mul (hd _ ht') (hu t ht') (norm_nonneg _) hd'

end Cue.FiniteTest
