import Cue.AnglePower

/-! # A shift of the parameter by angular integration by parts -/
noncomputable section
namespace Cue.AngleShift
open ZeroLocus Torus Complex AngleSmooth AngleCubic AngleField AnglePower MeasureTheory
open scoped ContDiff ComplexConjugate

def div (Y : Vec) (W : Weight) (p : Point) :=
  ∑ i, dAngle i (fun q => Y i q * W q) p

def pair (F W : Weight) := integrate (fun p => F p * W p)

def moment (R : ℝ → ℝ) (W : Weight) (k : ℂ) := pair (K R k) W

variable {R : ℝ → ℝ} {k : ℂ} {Y : Vec} {W F G : Weight}

theorem div_nice (hy : ∀ i, Nice (Y i)) (hw : Nice W) : Nice (div Y W) :=
  AngleSmooth.sum fun i => ((hy i).mul hw).angle i

theorem div_zero (hy : ∀ i, Nice (Y i)) (hw : Nice W) (t : ℝ) :
    integrate (div Y W) t = 0 := by
  unfold integrate div
  rw [integral_finset_sum _ fun i _ => angular_integrable cube_compact
    (((hy i).mul hw).angle i).smooth.continuous t]
  exact Finset.sum_eq_zero fun i _ => ((hy i).mul hw).cancel i t

theorem shift (hy : ∀ i, Nice (Y i)) (hw : Nice W) (hf : ContDiff ℝ 1 F)
    (hp : ∀ i, Function.Periodic F (step i)) (hg : Continuous G)
    (A : Weight) (ha : Nice A) (u : ℂ)
    (he : ∀ p, act Y F p = u*G p - u*F p*A p) (t : ℝ) :
    u * pair G W t = u * pair F (fun p => A p * W p) t - pair F (div Y W) t := by
  let H (i : Fin 3) (p : Point) := F p * (Y i p * W p)
  have hd (i : Fin 3) : ContDiff ℝ 1 (H i) := hf.mul ((hy i).mul hw).one
  have hz (i : Fin 3) : integrate (dAngle i (H i)) t = 0 :=
    periodic_cancellation (hd i) i t (boundary i ((hp i).mul (((hy i).mul hw).per i)) t)
  have h (p : Point) : ∑ i, dAngle i (H i) p =
      (u*(G p * W p) - u*(F p * (A p * W p))) + F p * div Y W p := by
    rw [show u*(G p * W p) - u*(F p * (A p * W p)) = act Y F p * W p by rw [he];ring]
    simp only [act,div,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold H
    rw [ang_mul _ (hf.differentiable_one p) (((hy i).mul hw).diff p)]
    ring
  have hi : integrate (fun p => ∑ i, dAngle i (H i) p) t = 0 := by
    unfold integrate
    rw [integral_finset_sum _ fun i _ => angular_integrable cube_compact
      (dAngle_continuous (hd i) i) t]
    exact Finset.sum_eq_zero fun i _ => hz i
  have h₁ := angular_integrable cube_compact (hg.mul hw.smooth.continuous) t
  have h₂ := angular_integrable cube_compact (hf.continuous.mul (ha.mul hw).smooth.continuous) t
  have h₃ := angular_integrable cube_compact
    (hf.continuous.mul (div_nice hy hw).smooth.continuous) t
  simp only [integrate,h] at hi
  simp only [Pi.mul_apply] at h₁ h₂ h₃
  have hs := (h₁.const_mul u).sub (h₂.const_mul u)
  change Integrable (fun x => u * (G (t,x) * W (t,x)) -
    u * (F (t,x) * (A (t,x) * W (t,x)))) (volume.restrict cube) at hs
  rw [integral_add hs h₃,
    integral_sub (h₁.const_mul u) (h₂.const_mul u),integral_const_mul,integral_const_mul] at hi
  unfold pair integrate
  linear_combination hi

def a (R : ℝ → ℝ) (W : Weight) (p : Point) := g R p * W p
def b (R : ℝ → ℝ) (W : Weight) := div (V R) W
def c (R : ℝ → ℝ) (W : Weight) (p : Point) := conj (g R p) * W p
def d (R : ℝ → ℝ) (W : Weight) := div (U R) W

theorem na (h : Path R) (hw : Nice W) : Nice (a R W) := (g_nice h).mul hw
theorem nb (h : Path R) (hw : Nice W) : Nice (b R W) := div_nice (V_nice h) hw
theorem nc (h : Path R) (hw : Nice W) : Nice (c R W) := (g_nice h).star.mul hw
theorem nd (h : Path R) (hw : Nice W) : Nice (d R W) := div_nice (U_nice h) hw

theorem step₁ (h : Path R) (hw : Nice W) (hk : 1 < k.re) (t : ℝ) :
    (k+1)*pair (L R k) W t =
    (k+1)*moment R (a R W) (k+1) t - moment R (b R W) (k+1) t := by
  have hf : ContDiff ℝ 1 (K R (k+1)) :=
    smooth (m := 1) h (by norm_num;linarith)
  have hg : Continuous (L R k) :=
    (smooth (m := 1) (k := k) h (by norm_num;linarith)).continuous.mul
      (nice h).star.smooth.continuous
  exact shift (V_nice h) hw hf (per h _) hg _ (g_nice h) _ (on_K h (by linarith)) t

theorem step₂ (h : Path R) (hw : Nice W) (hk : 1 < k.re) (t : ℝ) :
    (k+1)*moment R W k t =
    (k+1)*pair (L R k) (c R W) t - pair (L R k) (d R W) t := by
  have hf : ContDiff ℝ 1 (K R k) := smooth (m := 1) h (by norm_num;linarith)
  have hg : ContDiff ℝ 1 (L R k) := hf.mul (nice h).star.one
  exact shift (U_nice h) hw hg (fun i => (per h _ i).mul ((nice h).star.per i)) hf.continuous
    _ (g_nice h).star _ (on_L h hk) t

theorem lower (h : Path R) (hw : Nice W) (hk : 1 < k.re) (t : ℝ) :
    (k+1)^2 * moment R W k t =
    (k+1)^2 * moment R (a R (c R W)) (k+1) t -
    (k+1) * moment R (b R (c R W)) (k+1) t -
    (k+1) * moment R (a R (d R W)) (k+1) t +
    moment R (b R (d R W)) (k+1) t := by
  linear_combination (k+1)*step₂ h hw hk t + (k+1)*step₁ h (nc h hw) hk t - step₁ h (nd h hw) hk t

end Cue.AngleShift
