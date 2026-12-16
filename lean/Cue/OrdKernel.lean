import Cue.OrdLift
import Cue.OrdFinal

/-! # Separated kernels for integral reconstruction

The parameter, upper limit, and integration variable can be separated
before applying the continuation of physical interval pairings. -/
noncomputable section
namespace Cue.OrdKernel
open Complex Filter Set OrdBase
open scoped Topology ContDiff

abbrev Family := ℂ → ℝ → ℂ
abbrev Kernel := ℂ → ℝ → ℝ → ℂ

inductive Rect : Kernel → Prop
  | term {a : ℂ → ℂ} {b c : ℝ → ℂ} (ha : Differentiable ℂ a) (hb : ContDiff ℝ ∞ b)
      (hc : ContDiff ℝ ∞ c) : Rect (fun k s u => a k * b s * c u)
  | add {F G : Kernel} (hF : Rect F) (hG : Rect G) : Rect (fun k s u => F k s u + G k s u)

variable {F G : Kernel}

theorem Rect.radial (h : Rect F) (k : ℂ) (s : ℝ) : ContDiff ℝ ∞ (F k s) := by
  induction h with
  | term _ _ hc => exact contDiff_const.mul hc
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Rect.const (v : ℂ) : Rect (fun _ _ _ => v) := by
  simpa only [one_mul,mul_one] using Rect.term (differentiable_const v)
    (contDiff_const (c := (1:ℂ))) (contDiff_const (c := (1:ℂ)))

theorem Rect.par {a : ℂ → ℂ} (ha : Differentiable ℂ a) : Rect (fun k _ _ => a k) := by
  simpa only [mul_one] using Rect.term ha
    (contDiff_const (c := (1:ℂ))) (contDiff_const (c := (1:ℂ)))

theorem Rect.upper {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) : Rect (fun _ s _ => b s) := by
  simpa only [one_mul,mul_one] using Rect.term (differentiable_const (1:ℂ)) hb
    (contDiff_const (c := (1:ℂ)))

theorem Rect.lower {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) : Rect (fun _ _ u => c u) := by
  simpa only [one_mul] using Rect.term (differentiable_const (1:ℂ))
    (contDiff_const (c := (1:ℂ))) hc

theorem Rect.mul (hF : Rect F) (hG : Rect G) : Rect (fun k s u => F k s u * G k s u) := by
  induction hF with
  | term ha hb hc =>
    induction hG with
    | term hd he hf =>
      convert Rect.term (ha.mul hd) (hb.mul he) (hc.mul hf) using 1
      funext k s u
      simp only [Pi.mul_apply]
      ring
    | add _ _ h₁ h₂ => simp only [mul_add]; exact h₁.add h₂
  | add _ _ h₁ h₂ => simp only [add_mul]; exact h₁.add h₂

theorem Rect.sub (hF : Rect F) (hG : Rect G) : Rect (fun k s u => F k s u - G k s u) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hF.add ((Rect.const (-1)).mul hG)

theorem Rect.pow (h : Rect F) (n : ℕ) : Rect (fun k s u => F k s u ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact .const 1
  | succ n ih => simp only [pow_succ];exact ih.mul h

theorem Rect.sum {A : ℕ → Kernel} (n : ℕ) (hA : ∀ j, Rect (A j)) :
    Rect (fun k s u => ∑ j ∈ Finset.range n, A j k s u) := by
  induction n with
  | zero => simp only [Finset.sum_range_zero];exact .const 0
  | succ n ih => simp only [Finset.sum_range_succ];exact ih.add (hA n)

theorem Rect.der (h : Rect F) : Rect (fun k s => deriv (F k s)) := by
  induction h with
  | @term a b c ha hb hc =>
    convert Rect.term ha hb (contDiff_infty_iff_deriv.mp hc).2 using 1
    funext k s u
    exact (((contDiff_infty_iff_deriv.mp hc).1 u).hasDerivAt.const_mul _).deriv
  | add hF hG h₁ h₂ =>
    convert h₁.add h₂ using 1
    funext k s u
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hF.radial k s)).1 u)
      ((contDiff_infty_iff_deriv.mp (hG.radial k s)).1 u)

theorem Rect.iter (h : Rect F) (j : ℕ) : Rect (fun k s => iteratedDeriv j (F k s)) := by
  induction j with
  | zero => simpa
  | succ j ih => simp only [iteratedDeriv_succ];exact ih.der

theorem eval (p : Poly) : Rect (fun k _ u => Period.atPoint (Gauge.coordinates k u) p.denote) := by
  induction p.denote using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_C]
    exact .const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p m hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_X',Gauge.coordinates]
    by_cases hu : m = 5
    · subst m;simp only [Function.update_self];exact .lower Complex.ofRealCLM.contDiff
    simp only [Function.update_of_ne hu]
    by_cases hk : m = 4
    · simp only [hk,if_true];exact .par differentiable_id
    simp only [if_neg hk];exact .const 0

theorem coeff (j : ℕ) : Rect (fun k _ u => q k j u) :=
  Rect.sum (A := fun i k _ u => Gauge.q k i u * (stir i j * (u:ℂ)^j)) 7
    (fun i => (eval Input.Q[i]!).mul ((Rect.const _).mul
      ((Rect.lower Complex.ofRealCLM.contDiff).pow _)))

def test (l s u : ℝ) := ((u:ℂ)-l)^6 * ((u:ℂ)-s)^5

def weighted (l : ℝ) (j : ℕ) (k : ℂ) (s u : ℝ) := q k j u * test l s u

theorem supported (l : ℝ) (j : ℕ) : Rect (weighted l j) :=
  (coeff j).mul (Rect.mul ((Rect.lower (c := fun x => ((x:ℂ)-l)^6) ((Complex.ofRealCLM.contDiff.sub contDiff_const).pow 6)))
    (((Rect.lower Complex.ofRealCLM.contDiff).sub (Rect.upper Complex.ofRealCLM.contDiff)).pow 5))

def dual (l : ℝ) (k : ℂ) (s u : ℝ) :=
  ∑ j ∈ Finset.range 7, (-1:ℂ)^j * iteratedDeriv j (weighted l j k s) u

theorem rect (l : ℝ) : Rect (dual l) :=
  Rect.sum (A := fun j k s u => (-1:ℂ)^j * iteratedDeriv j (weighted l j k s) u) 7
    (fun j => (Rect.const _).mul ((supported l j).iter j))

end Cue.OrdKernel
