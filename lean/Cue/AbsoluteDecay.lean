import Cue.AbsoluteLeading

/-! # Leading terms on the logarithmic exterior scale

Write t = exp(-x). Near each of the three real transition parameters
we retain the modes that can attain the maximal real part. The omitted
terms tend to zero even after multiplication by exp(x/4). -/
noncomputable section
namespace Cue.AbsoluteDecay
open Complex Filter Set EdgeFactors Frobenius ExteriorGerm
open scoped Topology ContDiff

def t (x : ℝ) := Real.exp (-x)
def W (a : ℂ) (x : ℝ) := exp (a*x)
def M (x : ℝ) (k : ℂ) := Physical.original k (1+t x)
def Small (F : ℝ → ℂ) := Tendsto (fun x => W (1/4) x * F x) atTop (𝓝 0)

theorem positive (x : ℝ) : 0 < t x := Real.exp_pos _

theorem small_t : Tendsto t atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
    Eventually.of_forall positive⟩

theorem w_mul (a b : ℂ) (x : ℝ) : W a x * W b x = W (a+b) x := by
  rw [W,W,W,← exp_add,add_mul]

theorem w_norm (a : ℂ) (x : ℝ) : ‖W a x‖ = Real.exp (a.re*x) := by
  simp [W,norm_exp]

theorem w_power (a : ℂ) (x : ℝ) : (t x:ℂ)^(-a) = W a x := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (positive x).ne'),← ofReal_log (positive x).le]
  unfold t W
  rw [Real.log_exp,ofReal_neg,neg_mul_neg,mul_comm]

theorem w_t (x : ℝ) : (t x:ℂ) = W (-1) x := by simp [W,t]

theorem w_zero (x : ℝ) : W 0 x = 1 := by simp [W]

theorem w_shift (a : ℂ) (x u : ℝ) : W a (x+u) = W a x * W a u := by
  simp [W,mul_add,exp_add]

variable {F G : ℝ → ℂ} {a b : ℂ}

theorem Small.congr (h : Small F) (he : F =ᶠ[atTop] G) : Small G := by
  apply Tendsto.congr' _ h
  filter_upwards [he] with x hx
  rw [hx]

theorem Small.add (h : Small F) (g : Small G) : Small (fun x => F x + G x) := by
  unfold Small at *
  simpa only [mul_add,add_zero] using h.add g

theorem Small.sub (h : Small F) (g : Small G) : Small (fun x => F x - G x) := by
  unfold Small at *
  simpa only [mul_sub,sub_zero] using h.sub g

theorem Small.shift (h : Small F) (u : ℝ) : Small (fun x => F (x+u)) := by
  unfold Small at *
  have he := h.comp (tendsto_atTop_add_const_right atTop u tendsto_id)
  have hs := he.mul_const (W (1/4) u)⁻¹
  rw [zero_mul] at hs
  refine hs.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,id_eq,w_shift]
  have hn : W (1/4) u ≠ 0 := exp_ne_zero _
  field_simp

theorem decay (ha : a.re < -1/4)
    (hg : Tendsto G atTop (𝓝 b)) : Small (fun x => W a x * G x) := by
  have hs : (1/4+a).re < 0 := by norm_num;linarith
  have he : Tendsto (W (1/4+a)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [w_norm]
    exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hs).mpr tendsto_id)
  unfold Small
  simp_rw [← mul_assoc,w_mul]
  simpa only [zero_mul] using he.mul hg

theorem slow (ha : a.re < -1/4) (h : ContDiff ℝ ∞ F) :
    Small (fun x => W a x * F (t x)) :=
  decay ha (h.continuous.continuousAt.tendsto.comp
    (small_t.mono_right nhdsWithin_le_nhds))

theorem correction (ha : a.re < 3/4) (h : ContDiff ℝ ∞ F) :
    Small (fun x => W a x * (F (t x)-F 0)) := by
  have hd : ContinuousAt (dslope F 0) 0 :=
    continuousAt_dslope_same.mpr (h.differentiable (by simp) 0)
  have ht := hd.tendsto.comp (small_t.mono_right nhdsWithin_le_nhds)
  apply (decay (a := a+(-1)) (by norm_num;linarith) ht).congr
  filter_upwards with x
  have hx := sub_smul_dslope F 0 (t x)
  rw [sub_zero,real_smul] at hx
  simp only [Function.comp_apply,← hx,w_t,← mul_assoc,w_mul]

end Cue.AbsoluteDecay
