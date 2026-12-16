import Cue.EdgeSeq

/-! Exact evaluation of the physical transpose on one-sided power
tests, with a smooth cutoff near the wall. -/
noncomputable section
namespace Cue.EdgeTranspose
open EdgeForm EdgeSeq Filter Lebesgue
open scoped Topology ContDiff

variable {σ s : ℝ} {z : ℂ} {g : ℝ → ℂ}
def weight (σ : ℝ) (z : ℂ) (s : ℝ) := (t σ s:ℂ)^z

theorem t_deriv (σ s : ℝ) : HasDerivAt (t σ) σ s := by
  simpa [t] using ((hasDerivAt_id' s).sub_const 1).const_mul σ

theorem t_cont (σ : ℝ) : ContDiff ℝ ∞ (t σ) := by unfold t; fun_prop

theorem smooth_weight (z : ℂ) (h : 0 < t σ s) : ContDiffAt ℝ ∞ (weight σ z) s := by
  have he : weight σ z =ᶠ[𝓝 s] (fun y => Complex.exp ((Real.log (t σ y):ℂ) * z)) := by
    filter_upwards [((t_cont σ).continuous.continuousAt.eventually (lt_mem_nhds h))] with y hy
    have hp : 0 < t σ y := hy
    rw [weight,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      Complex.ofReal_log hp.le]
  exact (Complex.contDiff_exp.contDiffAt.comp s ((Complex.ofRealCLM.contDiff.contDiffAt.comp s
    ((t_cont σ).contDiffAt.log h.ne')).mul contDiffAt_const)).congr_of_eventuallyEq he

theorem weight_deriv (hz : z ≠ 0) (h : 0 < t σ s) :
    HasDerivAt (weight σ z) ((σ:ℂ)*(z*(t σ s:ℂ)^(z-1))) s := by
  simpa only [Complex.real_smul] using
    (hasDerivAt_ofReal_cpow_const h.ne' hz).scomp s (t_deriv σ s)

theorem weighted (hz : z ≠ 0) (h : 0 < t σ s) :
    δ s * deriv (weight σ z) s = weight σ z s * z := by
  rw [(weight_deriv hz h).deriv,← mul_assoc,
    show δ s * (σ:ℂ) = (t σ s:ℂ) by unfold δ t; push_cast; ring,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr h.ne'),Complex.cpow_one,weight]
  have h0 := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

theorem one (j : ℕ) (hz : z ≠ 0) (h : 0 < t σ s) (hg : ContDiff ℝ ∞ g) :
    transposeStep (fun y => weight σ z y * δ y ^ (j+1) * g y) s =
      weight σ z s * δ s ^ j * step z j g s := by
  let F (y : ℝ) := (y:ℂ)*g y
  have hf : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.mul hg
  have hd : HasDerivAt δ 1 s := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const 1
  have hm := (weight_deriv hz h).differentiableAt.hasDerivAt
  have hr := ((hm.fun_mul (hd.fun_pow (j+1))).fun_mul
    ((contDiff_infty_iff_deriv.mp hf).1 s).hasDerivAt).deriv
  rw [transposeStep,show (fun y : ℝ => (y:ℂ)*(weight σ z y * δ y^(j+1)*g y)) =
    fun y => weight σ z y * δ y^(j+1) * F y by funext;unfold F;ring,hr]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,step,pow_succ]
  change _ = _ * ((z+↑j+1)*(s:ℂ)*g s + δ s * deriv F s)
  rw [show F s = (s:ℂ)*g s from rfl]
  linear_combination (δ s ^ j * (s:ℂ) * g s) * weighted hz h

theorem many (j : ℕ) (hz : z ≠ 0) (h : 0 < t σ s) (hg : ContDiff ℝ ∞ g) :
    (transposeStep^[j] (fun y => weight σ z y * δ y ^ j * g y)) s =
      weight σ z s * go z j g s := by
  induction j generalizing s g with
  | zero => simp [go]
  | succ j ih =>
    have he : transposeStep (fun y => weight σ z y * δ y^(j+1)*g y) =ᶠ[𝓝 s]
        fun y => weight σ z y * δ y^j * step z j g y := by
      filter_upwards [(t_cont σ).continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact one _ hz hy hg
    have hi {f₁ f₂ : ℝ → ℂ} (he : f₁ =ᶠ[𝓝 s] f₂) (m : ℕ) :
        transposeStep^[m] f₁ =ᶠ[𝓝 s] transposeStep^[m] f₂ := by
      induction m with
      | zero => exact he
      | succ m hm =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact (EventuallyEq.rfl.mul hm).deriv
    rw [Function.iterate_succ_apply,(hi he j).eq_of_nhds,go,ih h (smooth_step z j hg)]

theorem op (k : ℂ) (hz : z ≠ 0) (h : 0 < t σ s) (hg : ContDiff ℝ ∞ g) :
    transpose k (fun y => weight σ z y * δ y ^ 3 * g y) s =
      weight σ z s * applyOp k z g s := by
  rw [transpose,applyOp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : (fun y : ℝ => Gauge.q k j y * (weight σ z y * δ y^3 * g y)) =
      fun y => weight σ z y * δ y ^ j * (R k j y * g y) := by
    funext y
    change _ = weight σ z y * ((y:ℂ)-1)^j *
      ((EdgeData.lead k j + ((y:ℂ)-1)*EdgeData.ev k y (EdgeData.tail j))*g y)
    unfold δ
    linear_combination (weight σ z y * g y) * EdgeData.coeff k y j hj
  rw [he,many j hz h ((smoothR k j).mul hg)]
  ring

def test (σ : ℝ) (z : ℂ) (g : ℝ → ℂ) (n : ℕ) (s : ℝ) :=
  weight σ z s * δ s ^ 3 * (cut σ n s * g s)

theorem zero (σ : ℝ) (z : ℂ) (g : ℝ → ℂ) (n : ℕ) (h : t σ s ≤ 0) :
    test σ z g n =ᶠ[𝓝 s] 0 := by
  have hh : x σ n s < 1 := lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h) zero_lt_one
  have hc : Continuous (x σ n) := continuous_const.mul (t_cont σ).continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
  simp [test,cut,mask,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (le_of_lt (show x σ n y < 1 from hy)))]

theorem smooth_test (σ : ℝ) (z : ℂ) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (test σ z g n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  rcases le_or_gt (t σ y) 0 with h|h
  · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (zero _ _ _ _ h)
  exact ((smooth_weight z h).mul (smoothδ.contDiffAt.pow 3)).mul
    (((seq_cut σ).smooth.2 n).contDiffAt.mul hg.contDiffAt)

end Cue.EdgeTranspose
