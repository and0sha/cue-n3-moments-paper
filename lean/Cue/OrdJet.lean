import Cue.OrdKernel

/-! # Finite radial jets varying holomorphically in the parameter

Work over a fixed open rectangle. The recursive formulation allows
one to gain one radial derivative from an integral with a moving limit. -/
noncomputable section
namespace Cue.OrdJet
open OrdKernel Filter Set
open scoped Topology ContDiff

def Jet (U : Set ℂ) (l : ℝ) : ℕ → Family → Prop
  | 0, F => ∀ k ∈ U, ∀ s ∈ Ioo l 1, AnalyticAt ℂ (fun z => F z s) k ∧ ContinuousAt (F k) s
  | n+1, F => (∀ k ∈ U, ∀ s ∈ Ioo l 1, AnalyticAt ℂ (fun z => F z s) k ∧
      DifferentiableAt ℝ (F k) s) ∧ Jet U l n (fun k => deriv (F k))

variable {F G : Family} {l : ℝ} {U : Set ℂ} {n j : ℕ} {s : ℝ} {k : ℂ}

theorem Jet.cont (h : Jet U l n F) (hk : k ∈ U) (hs : s ∈ Ioo l 1) : ContinuousAt (F k) s := by
  cases n with
  | zero => exact (h k hk s hs).2
  | succ n => exact (h.1 k hk s hs).2.continuousAt

theorem Jet.par (h : Jet U l n F) (hk : k ∈ U) (hs : s ∈ Ioo l 1) :
    AnalyticAt ℂ (fun z => F z s) k := by
  cases n with
  | zero => exact (h k hk s hs).1
  | succ n => exact (h.1 k hk s hs).1

theorem Jet.contDiff (h : Jet U l n F) (hk : k ∈ U) :
    ContDiffOn ℝ n (F k) (Ioo l 1) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hs => (h.cont hk hs).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun _ hs => (h.1 k hk _ hs).2.differentiableWithinAt,by simp,ih h.2⟩

theorem Jet.analytic (h : Jet U l n F) (hk : k ∈ U) (hs : s ∈ Ioo l 1) (hj : j ≤ n) :
    AnalyticAt ℂ (fun z => iteratedDeriv j (F z) s) k := by
  induction j generalizing n F with
  | zero => simp only [iteratedDeriv_zero];exact h.par hk hs
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [iteratedDeriv_succ']
      exact ih h.2 (by omega)

theorem Jet.down (h : Jet U l (n+1) F) : Jet U l n F := by
  induction n generalizing F with
  | zero => exact fun _ hk _ hs => ⟨h.par hk hs,h.cont hk hs⟩
  | succ n ih => exact ⟨h.1,ih h.2⟩

theorem Jet.congr (ho : IsOpen U) (h : Jet U l n F)
    (he : ∀ k ∈ U, ∀ s ∈ Ioo l 1, F k s = G k s) : Jet U l n G := by
  have hr (k : ℂ) (hk : k ∈ U) (s : ℝ) (hs : s ∈ Ioo l 1) : F k =ᶠ[𝓝 s] G k :=
    (isOpen_Ioo.eventually_mem hs).mono (he k hk)
  have hp (k : ℂ) (hk : k ∈ U) (s : ℝ) (hs : s ∈ Ioo l 1) :
      AnalyticAt ℂ (fun z => G z s) k :=
    (h.par hk hs).congr ((ho.eventually_mem hk).mono fun z hz => he z hz s hs)
  induction n generalizing F G with
  | zero => exact fun k hk s hs => ⟨hp k hk s hs,(h.cont hk hs).congr (hr k hk s hs)⟩
  | succ n ih =>
    refine ⟨fun k hk s hs => ⟨hp k hk s hs,
      (h.1 k hk s hs).2.congr_of_eventuallyEq (hr k hk s hs).symm⟩,?_⟩
    exact ih h.2 (fun k hk s hs => (hr k hk s hs).deriv_eq)
      (fun k hk s hs => (hr k hk s hs).deriv)
      (fun k hk s hs => (Jet.par (n := n) h.2 hk hs).congr
        ((ho.eventually_mem hk).mono fun z hz => (hr z hz s hs).deriv_eq))

theorem Jet.add (ho : IsOpen U) (hf : Jet U l n F) (hg : Jet U l n G) :
    Jet U l n (fun k s => F k s + G k s) := by
  induction n generalizing F G with
  | zero => exact fun _ hk _ hs => ⟨(hf.par hk hs).add (hg.par hk hs),
      (hf.cont hk hs).add (hg.cont hk hs)⟩
  | succ n ih =>
    refine ⟨fun k hk s hs => ⟨(hf.par hk hs).add (hg.par hk hs),
      (hf.1 k hk s hs).2.add (hg.1 k hk s hs).2⟩,?_⟩
    apply (ih hf.2 hg.2).congr ho
    exact fun k hk s hs => (deriv_add (hf.1 k hk s hs).2 (hg.1 k hk s hs).2).symm

theorem Jet.mul (ho : IsOpen U) (hf : Jet U l n F) (hg : Jet U l n G) :
    Jet U l n (fun k s => F k s * G k s) := by
  induction n generalizing F G with
  | zero => exact fun _ hk _ hs => ⟨(hf.par hk hs).mul (hg.par hk hs),
      (hf.cont hk hs).mul (hg.cont hk hs)⟩
  | succ n ih =>
    refine ⟨fun k hk s hs => ⟨(hf.par hk hs).mul (hg.par hk hs),
      (hf.1 k hk s hs).2.mul (hg.1 k hk s hs).2⟩,?_⟩
    apply ((ih hf.2 hg.down).add ho (ih hf.down hg.2)).congr ho
    exact fun k hk s hs => (deriv_mul (hf.1 k hk s hs).2 (hg.1 k hk s hs).2).symm

theorem sep {a : ℂ → ℂ} {b : ℝ → ℂ} (ha : Differentiable ℂ a) (hb : ContDiff ℝ ∞ b)
    (n : ℕ) : Jet U l n (fun k s => a k * b s) := by
  induction n generalizing b with
  | zero => exact fun _ _ _ _ => ⟨(ha.analyticAt _).mul analyticAt_const,
      continuousAt_const.mul hb.continuous.continuousAt⟩
  | succ n ih =>
    refine ⟨fun _ _ _ _ => ⟨(ha.analyticAt _).mul analyticAt_const,
      differentiableAt_const _ |>.mul ((contDiff_infty_iff_deriv.mp hb).1 _)⟩,?_⟩
    convert ih (contDiff_infty_iff_deriv.mp hb).2 using 1
    funext k s
    exact (((contDiff_infty_iff_deriv.mp hb).1 s).hasDerivAt.const_mul _).deriv

theorem Jet.const (v : ℂ) : Jet U l n (fun _ _ => v) := by
  simpa only [mul_one] using
    sep (U := U) (l := l) (differentiable_const v) (contDiff_const (c := (1:ℂ))) n

theorem Jet.inv (ho : IsOpen U) (hf : Jet U l n F)
    (hne : ∀ k ∈ U, ∀ s ∈ Ioo l 1, F k s ≠ 0) :
    Jet U l n (fun k s => (F k s)⁻¹) := by
  induction n with
  | zero =>
    exact fun k hk s hs => ⟨(hf.par hk hs).inv (hne k hk s hs),
      (hf.cont hk hs).inv₀ (hne k hk s hs)⟩
  | succ n ih =>
    have hd (k : ℂ) (hk : k ∈ U) (s : ℝ) (hs : s ∈ Ioo l 1) :=
      (hasDerivAt_inv (hne k hk s hs)).comp s (hf.1 k hk s hs).2.hasDerivAt
    refine ⟨fun k hk s hs => ⟨(hf.par hk hs).inv (hne k hk s hs),
      (hd k hk s hs).differentiableAt⟩,?_⟩
    have hi := ih hf.down
    apply (((Jet.const (-1)).mul ho (hi.mul ho hi)).mul ho hf.2).congr ho
    intro k hk s hs
    have h := (hd k hk s hs).deriv
    simp only [Function.comp_def] at h
    rw [h]
    simp [pow_two]

end Cue.OrdJet
