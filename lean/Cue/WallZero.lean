import Cue.MellinWall
import Cue.EdgeResidue

/-! # The ordinary pole of the two wall transforms
At w = 0 two indicial steps suffice, including for resonant k.
The value is a holomorphic function of k on Re k > −1. -/
noncomputable section
namespace Cue.WallZero
open Filter ResiduePhysical WeylCutoff EdgeData EdgeRec EdgeResidue EdgeMellin
open scoped Topology

variable {k w : ℂ}

def d (k w : ℂ) :=
  ind k (w+1) * (c k * (w+1)*(w+2)*(3*k+w+5)*(4*k+w+9)*(4*k+2*w+5))

theorem factor (k w : ℂ) : CommonDen.denom (ind k) 2 (w-1) = w * d k w := by
  rw [CommonDen.succ,sub_add_cancel,CommonDen.denom,Finset.prod_range_one]
  simp only [Nat.cast_zero,add_zero,d]
  conv_lhs => rhs; unfold ind
  ring

theorem unit (hk : -1 < k.re) : d k 0 ≠ 0 := by
  unfold d
  apply mul_ne_zero (EdgeRec.nz hk (by norm_num))
  unfold c
  simp only [ne_eq,mul_eq_zero]
  push Not
  repeat' constructor
  all_goals intro h; have h' := congrArg Complex.re h;norm_num at h' <;> linarith

def constant (i : Bool) (k : ℂ) := numerator i 1 k 0 / d k 0

theorem analytic (i : Bool) (hk : -1 < k.re) :
    AnalyticAt ℂ (constant i) k := by
  have h : Differentiable ℂ (fun k => d k 0) := by unfold d ind c;fun_prop
  have h₁ : AnalyticAt ℂ (fun z => numerator i 1 z 0) k := by
    have hv : Differentiable ℂ (fun _ : ℂ => (0:ℂ)-1) := differentiable_const _
    refine EdgeJoint.joint i (hv.add_const (((1:ℕ)+1:ℕ):ℂ)) (EdgeParams.shifted i hv 2).1 hk ?_
    norm_num
  exact h₁.div (h.analyticAt _) (unit hk)

theorem division (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    w * mellin (physical i χ k) w = numerator i 1 k w / d k w := by
  have hd : CommonDen.denom (ind k) 2 (w-1) ≠ 0 := by
    rw [CommonDen.succ,sub_add_cancel,CommonDen.denom,Finset.prod_range_one]
    exact mul_ne_zero (EdgeRec.nz hk (by simp;linarith)) (EdgeRec.nz hk hw)
  have h := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) 2 (w-1)
    (by simp;linarith) hd
  rw [factor] at hd h
  rw [(MellinWall.full i hk hw).2,eq_div_iff (mul_ne_zero_iff.mp hd).2,numerator,
    ← h,transform,continued]
  ring

theorem residue (i : Bool) (hk : -1 < k.re) :
    Endpoint.HasResidue (transform i k) 0 (constant i k) := by
  have ha : Differentiable ℂ (d k) := by unfold d ind;fun_prop
  have hm := (numerator_w i hk (w := 0) (n := 1) (by norm_num)).div (ha.analyticAt 0) (unit hk)
  refine ⟨_,hm,rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((ha.continuous.tendsto 0).eventually (eventually_ne_nhds (unit hk))),
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show -1 < (0:ℂ).re by norm_num))] with w hw hd hr
  have hu : d k w ≠ 0 := hd
  have hn : CommonDen.denom (ind k) 2 (w-1) ≠ 0 := by
    rw [factor]
    exact mul_ne_zero hw hu
  have h := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) 2 (w-1)
    (by have : -1 < w.re := hr; simp;linarith) hn
  rw [factor] at h
  change numerator i 1 k w / d k w = _
  rw [div_eq_iff hu,numerator,← h,transform,continued]
  ring

theorem limit (i : Bool) (hk : -1 < k.re) :
    Tendsto (fun y : ℝ => (y:ℂ)*mellin (physical i χ k) y) (𝓝[>] 0) (𝓝 (constant i k)) := by
  have ha : Differentiable ℂ (d k) := by unfold d ind;fun_prop
  have hm := (numerator_w i hk (w := 0) (n := 1) (by norm_num)).div (ha.analyticAt 0) (unit hk)
  have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (hm.continuousAt.tendsto.comp ht).congr' (Eventually.mono self_mem_nhdsWithin
    fun y hy => (division i hk (w := y) hy).symm)

end Cue.WallZero
