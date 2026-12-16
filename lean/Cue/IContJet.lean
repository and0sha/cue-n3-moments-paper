import Cue.IContSplit

/-! # Entire factors arising from the recentering Jacobian

Differentiating U(q)^w costs at most one extra factor w at each
step. This keeps the endpoint subtractions independent of w.
-/
noncomputable section
namespace Cue.IContJet

open InnerFactor Set Filter
open MixedTaylor (D)
open scoped Topology ContDiff

def Smooth (f : Space → ℂ) := ∀ p : E, p.2.2 ∈ circle → ContDiffAt ℝ ∞ f (0,p)
def e : Space := (1,0)
def L (σ : ℝ) (x : Space) := Complex.log (U σ x)
def twisted (σ : ℝ) (w : ℂ) (f : Space → ℂ) (x : Space) :=
  Complex.exp (w * L σ x) * f x
def extra (σ : ℝ) (f : Space → ℂ) (x : Space) := D e (L σ) x * f x

variable {f g : Space → ℂ} {p : E} {σ : ℝ}

theorem smooth_L (σ : ℝ) : Smooth (L σ) := by
  intro p _
  have hl : ContDiffAt ℂ ∞ Complex.log (U σ (0,p) : ℂ) :=
    Complex.contDiffAt_log (by simp [center_zero])
  exact (hl.restrict_scalars ℝ).comp (f := fun z : Space => (U σ z : ℂ)) (0,p)
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (smooth_U σ p))

theorem Smooth.d (h : Smooth f) : Smooth (D e f) := by
  intro p hp
  exact ((h p hp).fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffAt_const

theorem Smooth.extra' (h : Smooth f) (σ : ℝ) : Smooth (extra σ f) :=
  fun p hp => ((smooth_L σ).d p hp).mul (h p hp)

theorem Smooth.twist (h : Smooth f) (σ : ℝ) (w : ℂ) : Smooth (twisted σ w f) :=
  fun p hp => (contDiffAt_const.mul (smooth_L σ p hp)).cexp.mul (h p hp)

theorem iter_congr {x : Space} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    (D e)^[n] f =ᶠ[𝓝 x] (D e)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ g]
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    exact congrArg (fun t : Space →L[ℝ] ℂ => t e) hz.fderiv_eq

theorem iter_lin (h : Smooth f) (h' : Smooth g) (hp : p.2.2 ∈ circle)
    (c : ℂ) (n : ℕ) :
    (D e)^[n] (fun x => f x + c * g x) =ᶠ[𝓝 ((0,p) : Space)] fun x =>
      (D e)^[n] f x + c * (D e)^[n] g x := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have hf : ContDiffAt ℝ 1 ((D e)^[n] f) (0,p) := (InnerTaylor.iterAt (h p hp) _ _).of_le (by simp)
    have hg : ContDiffAt ℝ 1 ((D e)^[n] g) (0,p) := (InnerTaylor.iterAt (h' p hp) _ _).of_le (by simp)
    filter_upwards [ih.eventuallyEq_nhds,hf.eventually (by simp),hg.eventually (by simp)]
      with z hz h₁ h₂
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ n f,Function.iterate_succ_apply' _ n g]
    have hh := ((h₁.differentiableAt one_ne_zero).hasFDerivAt.add
      ((h₂.differentiableAt one_ne_zero).hasFDerivAt.const_mul c)).congr_of_eventuallyEq hz
    exact congrArg (fun t : Space →L[ℝ] ℂ => t e) hh.fderiv

theorem first (h : Smooth f) (hp : p.2.2 ∈ circle) (σ : ℝ) (w : ℂ) :
    D e (twisted σ w f) =ᶠ[𝓝 ((0,p):Space)] fun x =>
      twisted σ w (D e f) x + w * twisted σ w (extra σ f) x := by
  have hf : ContDiffAt ℝ 1 f (0,p) := (h p hp).of_le (by simp)
  have hl : ContDiffAt ℝ 1 (L σ) (0,p) := (smooth_L σ p hp).of_le (by simp)
  filter_upwards [hf.eventually (by simp),hl.eventually (by simp)] with z h₁ h₂
  have hh := (((h₂.differentiableAt one_ne_zero).hasFDerivAt.const_mul w).cexp).fun_mul
    (h₁.differentiableAt one_ne_zero).hasFDerivAt
  unfold twisted D
  rw [hh.fderiv]
  simp [extra,D]
  ring

theorem step (h : Smooth f) (hp : p.2.2 ∈ circle) (σ : ℝ) (w : ℂ) (n : ℕ) :
    (D e)^[n+1] (twisted σ w f) (0,p) =
      (D e)^[n] (twisted σ w (D e f)) (0,p) +
        w * (D e)^[n] (twisted σ w (extra σ f)) (0,p) := by
  rw [Function.iterate_succ_apply]
  exact ((iter_congr (first h hp σ w) n).trans
    (iter_lin (h.d.twist σ w) ((h.extra' σ).twist σ w) hp w n)).self_of_nhds

theorem lifted (H : Envelope) (σ : ℝ) (k w : ℂ) (p : E) (n : ℕ) :
    InnerExpansion.jet H σ k w n p =
      (D e)^[n] (twisted σ w (lift H σ k 0)) (0,p) := by
  apply (iter_congr _ n).self_of_nhds
  have hu : (U σ (0,p):ℂ) ≠ 0 := by simp [center_zero]
  filter_upwards [(Complex.continuous_ofReal.continuousAt.comp
    (smooth_U σ p).continuousAt).eventually_ne hu] with x hx
  change (U σ x:ℂ) ≠ 0 at hx
  simp only [lift,twisted,L,mul_zero,Complex.exp_zero,one_mul,
    Complex.cpow_def_of_ne_zero hx,mul_assoc,mul_comm (Complex.log (U σ x)) w]

end Cue.IContJet
