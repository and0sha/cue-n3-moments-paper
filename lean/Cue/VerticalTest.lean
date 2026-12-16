import Cue.EdgeResidue

/-! # Test functions with polynomial parameter dependence
The radial factors are smooth, and the parameter factors are finite
polynomials. This subclass of the allowed tests controls growth on
unbounded vertical strips and is closed under radial differentiation. -/
noncomputable section
namespace Cue.VerticalTest
open Filter Set
open scoped ContDiff Topology

inductive Sep : (ℂ → ℝ → ℂ) → Prop
  | par : Sep (fun k _ => k)
  | rad {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) : Sep (fun _ t => b t)
  | add {F G} (hF : Sep F) (hG : Sep G) : Sep (fun k t => F k t + G k t)
  | mul {F G} (hF : Sep F) (hG : Sep G) : Sep (fun k t => G k t * F k t)

variable {F G : ℂ → ℝ → ℂ}

theorem Sep.radial (h : Sep F) (k : ℂ) : ContDiff ℝ ∞ (F k) := by
  induction h with
  | par => exact contDiff_const
  | rad h => exact h
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact b.mul a

theorem Sep.der (h : Sep F) : Sep (fun k => deriv (F k)) := by
  induction h with
  | par =>
    rw [show (fun k => deriv (fun _ : ℝ => k)) = (fun _ : ℂ => fun _ : ℝ => (0 : ℂ)) by
      funext k t; exact deriv_const _ _]
    exact .rad contDiff_const
  | rad h => exact .rad (contDiff_infty_iff_deriv.mp h).2
  | @add F G hF hG ihF ihG =>
    convert ihF.add ihG using 1
    funext k t
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)
  | @mul F G hF hG ihF ihG =>
    convert (hF.mul ihG).add (ihF.mul hG) using 1
    funext k t
    exact deriv_mul ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)

theorem Sep.sum (n : ℕ) {f : ℕ → ℂ → ℝ → ℂ} (h : ∀ i, Sep (f i)) :
    Sep (fun k t => ∑ i ∈ Finset.range n, f i k t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .rad contDiff_const
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

def Parametric (a : ℂ → ℂ) := Sep (fun k _ => a k)

theorem Sep.eval (h : Sep F) (s : ℝ) : Parametric (fun k => F k s) := by
  induction h with
  | par => exact .par
  | rad _ => exact .rad contDiff_const
  | add _ _ a b => exact Sep.add a b
  | mul _ _ a b => exact Sep.mul a b

theorem Parametric.const (v : ℂ) : Parametric (fun _ => v) := Sep.rad contDiff_const

theorem Parametric.add {a b : ℂ → ℂ} (ha : Parametric a) (hb : Parametric b) :
    Parametric (fun k => a k + b k) := Sep.add ha hb

theorem Parametric.mul {a b : ℂ → ℂ} (ha : Parametric a) (hb : Parametric b) :
    Parametric (fun k => a k * b k) := Sep.mul hb ha

theorem Parametric.sub_const {a : ℂ → ℂ} (ha : Parametric a) (c : ℂ) :
    Parametric (fun k => a k - c) := by
  simpa only [sub_eq_add_neg] using ha.add (const (-c))

theorem bound (h : Sep F) {K : Set ℝ} (hK : IsCompact K) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : ℂ, ∀ s ∈ K, ‖F k s‖ ≤ C*(1+‖k‖)^N := by
  induction h with
  | par =>
    exact ⟨1,1,zero_le_one,fun _ _ _ => by simp⟩
  | @rad f hf =>
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨|C|,0,abs_nonneg _,fun k s hs => by simpa using (hC _ hs).trans (le_abs_self _)⟩
  | add _ _ a b =>
    obtain ⟨A,m,hA,ha⟩ := a
    obtain ⟨B,n,hB,hb⟩ := b
    refine ⟨A+B,m+n,by positivity,fun k s hs => ?_⟩
    rw [add_mul]
    have hk : 1 ≤ 1+‖k‖ := le_add_of_nonneg_right (norm_nonneg _)
    apply (norm_add_le _ _).trans
    exact add_le_add ((ha k s hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk (Nat.le_add_right _ _)) hA))
      ((hb k s hs).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hk (Nat.le_add_left _ _)) hB))
  | mul _ _ a b =>
    obtain ⟨A,m,hA,ha⟩ := a
    obtain ⟨B,n,hB,hb⟩ := b
    refine ⟨B*A,n+m,by positivity,fun k s hs => ?_⟩
    rw [norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (hb k s hs) (ha k s hs) (norm_nonneg _) (by positivity)

end Cue.VerticalTest
