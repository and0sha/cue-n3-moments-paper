import Cue.AbsoluteBridge

/-! # Transfer of absolute normalizations at a leading-root collision

The two cleared Mellin numerators specialize to the very same integral.
Remove the root difference before specializing. The remaining indicial
product is common to both faces. -/
noncomputable section
namespace Cue.AbsoluteMeet
open Complex Filter Set EdgeFactors EdgeResidue AbsoluteForm AbsoluteBridge FirstTransfer
open Cone hiding D
open EdgeData hiding D
open scoped Topology

variable {f : Face} {d p : ℂ} {F X Y : ℂ → ℂ}

def residual (x k w : ℂ) :=
  2*c k*w*(w+1)*(w+2)*(w-x)*CommonDen.denom (ind k) 26 w

theorem continuous (f : Face) (h : Continuous X) :
    Continuous (fun k => residual (X k) k (root f k)) := by
  have hr := (diff_root f).continuous
  have hi : Continuous (fun k => CommonDen.denom (ind k) 26 (root f k)) := by
    unfold CommonDen.denom
    exact continuous_finset_prod _ (fun j _ => by unfold ind c;fun_prop)
  unfold residual
  exact Continuous.mul (by unfold c;fun_prop) hi

theorem remove (h : Proportional f d) (hp : p ∈ strip)
    (hx : Continuous X) (hs : (left f = X ∧ right f = Y) ∨ (left f = Y ∧ right f = X))
    (ha : Continuous F) (he : ∀ k, Q f k = (root f k - Y k) * F k)
    (hn : ∀ k, root f k = Y k → k = p) :
    N f p * F p = residual (X p) p (root f p) * (d * P f p) := by
  have hs' : IsOpen strip :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have ht : ∀ᶠ z in 𝓝[≠] p, N f z * F z = residual (X z) z (root f z) * (d * P f z) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hs'.mem_nhds hp)] with z hz hz'
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show root f z ≠ Y z from fun e => hz (hn z e)))
    have hd : D f z = (root f z - Y z) * residual (X z) z (root f z) := by
      rcases hs with ⟨a,b⟩|⟨a,b⟩ <;> rw [D,tailProd,rest,a,b,residual] <;> ring
    rw [mul_left_comm,← he,cleared h hz',hd,mul_assoc]
  exact tendsto_nhds_unique
    (((analyticN f hp).continuousAt.mul ha.continuousAt).continuousWithinAt.tendsto.congr' ht)
    (((continuous f hx).mul (continuous_const.mul (analyticP f).continuous)).continuousWithinAt.tendsto)

theorem product_nonzero {k w : ℂ} (hc : c k ≠ 0) (hw : 0 < w.re)
    (h₂ : (w₂ k).re ≤ w.re) (h₃ : (w₃ k).re ≤ w.re) (h₄ : (w₄ k).re ≤ w.re) :
    CommonDen.denom (ind k) 26 w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  norm_num [ind,hc]
  unfold w₂ at h₂
  unfold w₃ at h₃
  unfold w₄ at h₄
  norm_num at h₂ h₃ h₄
  repeat' constructor
  all_goals intro e;have h₀ := congrArg re e;norm_num at h₀;linarith [Nat.cast_nonneg (α := ℝ) j]

theorem four : residual (w₂ (-4)) (-4) 7 ≠ 0 := by
  refine mul_ne_zero (by norm_num [c,w₂]) ?_
  apply product_nonzero <;> norm_num [c,w₂,w₃,w₄]

theorem halves : residual (w₄ (-5/2)) (-5/2) (5/2) ≠ 0 := by
  refine mul_ne_zero (by norm_num [c,w₄]) ?_
  apply product_nonzero <;> norm_num [c,w₂,w₃,w₄]

end Cue.AbsoluteMeet
