import Cue.DualPoly
import Cue.Continuation

/-!
# Repeated descent on parameter-dependent tests

The test class is closed under translation of the parameter, products,
differentiation in log-radius, and addition. It includes the entire
exponential twist in the physical pairing.
-/
noncomputable section
namespace Cue.ShiftTests
open TestFamily Lowering WeakParts Filter
open scoped ContDiff Topology

inductive Good : (ℂ → ℝ → ℂ) → Prop
  | par {a : ℂ → ℂ} (ha : Differentiable ℂ a) : Good (fun k _ => a k)
  | rad {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) : Good (fun _ t => b t)
  | twist {a : ℂ → ℂ} (ha : Differentiable ℂ a) :
      Good (fun k t => Complex.exp (a k * t))
  | add {F G} (hF : Good F) (hG : Good G) :
      Good (fun k t => F k t + G k t)
  | mul {F G} (hF : Good F) (hG : Good G) :
      Good (fun k t => F k t * G k t)

variable {F G : ℂ → ℝ → ℂ} {l r : ℝ}

theorem Good.radial (h : Good F) (k : ℂ) : ContDiff ℝ ∞ (F k) := by
  induction h with
  | par _ => exact contDiff_const
  | rad h => exact h
  | twist _ => exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Good.parameter (h : Good F) (t : ℝ) :
    Differentiable ℂ (fun k => F k t) := by
  induction h with
  | par h => exact h
  | rad _ => exact differentiable_const _
  | twist ha => exact (ha.mul_const _).cexp
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Good.joint (h : Good F) :
    Continuous (fun p : ℂ × ℝ => F p.1 p.2) := by
  induction h with
  | par h => exact h.continuous.comp continuous_fst
  | rad h => exact h.continuous.comp continuous_snd
  | twist ha =>
    exact Complex.continuous_exp.comp ((ha.continuous.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp continuous_snd))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Good.down (h : Good F) : Good (fun k => F (k-1)) := by
  induction h with
  | par ha => exact .par (ha.comp (differentiable_id.sub_const 1))
  | rad h => exact .rad h
  | twist ha => exact .twist (ha.comp (differentiable_id.sub_const 1))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Good.der (h : Good F) : Good (fun k => deriv (F k)) := by
  induction h with
  | @par a _ =>
    rw [show (fun k => deriv (fun _ : ℝ => a k)) = (fun _ : ℂ => fun _ : ℝ => (0 : ℂ)) by
      funext k t; exact deriv_const _ _]
    exact .rad contDiff_const
  | rad h => exact .rad (contDiff_infty_iff_deriv.mp h).2
  | @twist a ha =>
    convert (Good.twist ha).mul (.par ha) using 1
    funext k t
    have he := (Complex.hasDerivAt_exp (a k * (t:ℂ))).comp _ ((hasDerivAt_id' (t:ℂ)).const_mul (a k))
    simpa using he.comp_ofReal.deriv
  | @add F G hF hG ihF ihG =>
    convert ihF.add ihG using 1
    funext k t
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)
  | @mul F G hF hG ihF ihG =>
    convert (ihF.mul hG).add (hF.mul ihG) using 1
    funext k t
    exact deriv_mul ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)

theorem Good.coefficient (q : Poly) : Good (fun k => coeff k q) := by
  unfold coeff
  induction q.denote using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact .rad contDiff_const
  | add q r hq hr =>
    simp only [map_add]
    exact hq.add hr
  | mul_X q m hq =>
    simp only [map_mul, Period.atPoint, MvPolynomial.eval₂Hom_X']
    apply hq.mul
    by_cases hu : m = 5
    · subst m
      simp only [Gauge.coordinates, Function.update_self]
      exact .rad (Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff)
    simp only [Gauge.coordinates, Function.update_of_ne hu]
    by_cases hk : m = 4
    · simp only [hk, if_true]
      exact .par differentiable_id
    simp only [if_neg hk]
    exact .rad contDiff_const

def Ready (l r : ℝ) (F : ℂ → ℝ → ℂ) := Good F ∧ ∀ k, Test l r (F k)

theorem Ready.down (h : Ready l r F) : Ready l r (fun k => F (k-1)) :=
  ⟨h.1.down, fun _ => h.2 _⟩

theorem Ready.mul (h : Ready l r F) (g : Good G) :
    Ready l r (fun k t => G k t * F k t) :=
  ⟨g.mul h.1, fun k => ⟨(g.radial k).mul (h.1.radial k),
    vanish_product (h.2 k).2.1 _, vanish_product (h.2 k).2.2 _⟩⟩

theorem Ready.add (h : Ready l r F) (g : Ready l r G) :
    Ready l r (fun k t => F k t + G k t) :=
  ⟨h.1.add g.1, fun k => ⟨(h.1.radial k).add (g.1.radial k),
    by simpa using (h.2 k).2.1.add (g.2 k).2.1,
    by simpa using (h.2 k).2.2.add (g.2 k).2.2⟩⟩

theorem Ready.sub (h : Ready l r F) (g : Ready l r G) :
    Ready l r (fun k t => F k t - G k t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add (g.mul (Good.rad (b := fun _ => (-1:ℂ)) contDiff_const))

theorem Ready.der (h : Ready l r F) : Ready l r (fun k => deriv (F k)) :=
  ⟨h.1.der, fun k => ⟨h.1.der.radial k, vanish_deriv (h.2 k).2.1,
    vanish_deriv (h.2 k).2.2⟩⟩

theorem Ready.iter (h : Ready l r F) (n : ℕ) : Ready l r (fun k => iteratedDeriv n (F k)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih => simp only [iteratedDeriv_succ]; exact ih.der

theorem Ready.sum (n : ℕ) {f : ℕ → ℂ → ℝ → ℂ} (h : ∀ i, Ready l r (f i)) :
    Ready l r (fun k t => ∑ i ∈ Finset.range n, f i k t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨.rad contDiff_const, fun _ => ⟨contDiff_const, EventuallyEq.rfl, EventuallyEq.rfl⟩⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

end Cue.ShiftTests
