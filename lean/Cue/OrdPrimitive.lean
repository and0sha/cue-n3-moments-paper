import Cue.OrdJet

/-! # Volterra pairings and finite-jet regularity

A continuous upper-limit primitive is available from weak integrability
alone. After each gain in regularity for the moment, the primitive
gains one more derivative, still holomorphic in the parameter. -/
noncomputable section
namespace Cue.OrdPrimitive
open OrdKernel OrdJet MeasureTheory Set Filter Physical
open scoped Topology ContDiff

def base (l : ℝ) (c : ℝ → ℂ) (k : ℂ) (s : ℝ) :=
  ∫ u in l..s, original k u * c u

def body (l : ℝ) (F : Kernel) (k : ℂ) (s : ℝ) :=
  ∫ u in l..s, original k u * F k s u

def Input (U : Set ℂ) (l : ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => Jet U l n original

variable {F G : Kernel} {U : Set ℂ} {l s : ℝ} {c : ℝ → ℂ} {n : ℕ} {k : ℂ}

theorem interval (hc : Continuous c) (hk : -1 < k.re) (hl : 0 < l) (hs : l ≤ s) :
    IntervalIntegrable (fun u => original k u * c u) volume l s :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (WeylStrip.physical hl hs hk hc).1

theorem base_cont (hc : Continuous c) (hk : -1 < k.re) (hl : 0 < l) (hs : s ∈ Ioo l 1) :
    ContinuousAt (base l c k) s := by
  have he : l ≤ 1 := (hs.1.trans hs.2).le
  have hi := (WeylStrip.physical hl he hk hc).1
  rw [← uIcc_of_le he] at hi
  exact (intervalIntegral.continuousOn_primitive_interval hi).continuousAt
    (by rw [uIcc_of_le he];exact Icc_mem_nhds hs.1 hs.2)

theorem base_deriv (hc : Continuous c) (hk : -1 < k.re) (hl : 0 < l) (hs : s ∈ Ioo l 1)
    (hh : ContinuousAt (original k) s) :
    HasDerivAt (base l c k) (original k s * c s) s := by
  have hi := (WeylStrip.physical hl (hs.1.trans hs.2).le hk hc).1
  exact intervalIntegral.integral_hasDerivAt_right (interval hc hk hl hs.1.le)
    ⟨Icc l 1,Icc_mem_nhds hs.1 hs.2,hi.aestronglyMeasurable⟩
    (hh.mul hc.continuousAt)

theorem base_jet (ho : IsOpen U) (hu : ∀ k ∈ U, -1 < k.re) (hl : 0 < l)
    (hc : ContDiff ℝ ∞ c) (h : Input U l n) :
    Jet U l n (base l c) := by
  cases n with
  | zero =>
    exact fun _ hk _ hs => ⟨WeylStrip.analytic_ds hl hs.1.le (hu _ hk) hc.continuous,
      base_cont hc.continuous (hu _ hk) hl hs⟩
  | succ n =>
    have hm : Jet U l n original := h
    have hd (k : ℂ) (hk : k ∈ U) (s : ℝ) (hs : s ∈ Ioo l 1) :=
      base_deriv hc.continuous (hu k hk) hl hs (hm.cont hk hs)
    refine ⟨fun k hk s hs => ⟨WeylStrip.analytic_ds hl hs.1.le (hu _ hk) hc.continuous,
      (hd k hk s hs).differentiableAt⟩,?_⟩
    have hh : Jet U l n (fun _ => c) := by
      simpa only [one_mul] using sep (U := U) (l := l) (differentiable_const (1:ℂ)) hc n
    exact (hm.mul ho hh).congr ho (fun k hk s hs => (hd k hk s hs).deriv.symm)

theorem term {a : ℂ → ℂ} {b c : ℝ → ℂ} (k : ℂ) (l s : ℝ) :
    body l (fun z t u => a z * b t * c u) k s = a k * b s * base l c k s := by
  rw [body,base,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun u _ => by ring)

theorem add (hf : Rect F) (hg : Rect G) (hk : -1 < k.re) (hl : 0 < l) (hs : l ≤ s) :
    body l (fun k s u => F k s u + G k s u) k s = body l F k s + body l G k s := by
  simp only [body,mul_add]
  exact intervalIntegral.integral_add (interval (hf.radial k s).continuous hk hl hs)
    (interval (hg.radial k s).continuous hk hl hs)

theorem boost (ho : IsOpen U) (hu : ∀ k ∈ U, -1 < k.re) (hl : 0 < l)
    (hf : Rect F) (h : Input U l n) : Jet U l n (body l F) := by
  induction hf with
  | term ha hb hc =>
    exact ((sep ha hb n).mul ho (base_jet ho hu hl hc h)).congr ho
      (fun k _ s _ => (term k l s).symm)
  | add hf hg ih₁ ih₂ =>
    exact (ih₁.add ho ih₂).congr ho (fun k hk s hs => (add hf hg (hu k hk) hl hs.1.le).symm)

theorem diagonal (ho : IsOpen U) (hf : Rect F) (n : ℕ) :
    Jet U l n (fun k s => F k s s) := by
  induction hf with
  | term ha hb hc =>
    convert sep ha (hb.mul hc) n (U := U) (l := l) using 1
    funext k s
    simp only [mul_assoc]
  | add _ _ h₁ h₂ => exact h₁.add ho h₂

end Cue.OrdPrimitive
