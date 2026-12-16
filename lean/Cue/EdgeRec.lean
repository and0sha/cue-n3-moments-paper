import Cue.EdgeWeak

/-! # Indicial descent of the physical Mellin transform
Our variable z is w−1, so the initial holomorphic half-plane
Re z > 0 is supplied by local integrability of the original moment. -/
noncomputable section
namespace Cue.EdgeRec
open EdgeForm EdgeSeq EdgeTranspose EdgeWeak EdgeData ShiftTests ResiduePhysical
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

def Space (i : Bool) := {F : ℂ → ℝ → ℂ // Ready (endpt i) (endpt i) F}
def initial {i : Bool} (k : ℂ) (f : Space i) (z : ℂ) := M i k z (f.val z)

variable {i : Bool} {k z : ℂ}

theorem entire (k : ℂ) : Differentiable ℂ (ind k) := by unfold ind; fun_prop

theorem nz (hk : -1 < k.re) (hz : 0 < z.re) : ind k z ≠ 0 := by
  unfold ind c
  simp only [ne_eq,mul_eq_zero]
  push Not
  repeat' constructor
  all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith

theorem integrable (hk : -1 < k.re) (hz : 0 < z.re) {f : ℝ → ℂ} (hf : Continuous f) (i : Bool) :
    IntegrableOn (fun s => Physical.original k s * (weight (sign i) z s * f s)) (I i) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := l i) (b := r i)).exists_bound_of_continuousOn
    hf.continuousOn
  apply ((base i hk).norm.mul_const C).mono' (meas i hk z hf)
  filter_upwards [ae i] with s hs
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (wle hs hz)).trans
    (hC s (Ioo_subset_Icc_self hs))) (norm_nonneg _)

theorem analytic (hk : -1 < k.re) (f : Space i) (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (initial k f) z := by
  let U := {x : ℂ | 0 < x.re} ∩ ball z 1
  have openU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have h := f.property.1
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := l i) (b := r i))).exists_bound_of_continuousOn h.joint.continuousOn
  refine Outer.analytic_integral (F := fun y s => Physical.original k s *
    (weight (sign i) y s * f.val y s)) openU
    (fun y => meas i hk y (h.radial y).continuous) ((base i hk).norm.mul_const C) ?_ ?_
    z ⟨hz,mem_ball_self zero_lt_one⟩
  · filter_upwards [ae i] with s hs
    have hn : (t (sign i) s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
    exact (differentiable_const _ |>.mul
      ((differentiable_id.const_cpow (.inl hn)).mul (h.parameter s))).differentiableOn
  · filter_upwards [ae i] with s hs
    intro y hy
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (wle hs hy.1)).trans
      (hC (y,s) ⟨ball_subset_closedBall hy.2,Ioo_subset_Icc_self hs⟩)) (norm_nonneg _)

theorem move (k : ℂ) (f : Space i) :
    ∃ g : Space i, ∀ z : ℂ, ∀ s : ℝ, applyOp k z (f.val z) s =
      ind k (z+1) * f.val z s - (t (sign i) s:ℂ) * g.val (z+1) s := by
  obtain ⟨F,hF,he⟩ := EdgeForm.split k f.property
  refine ⟨⟨_,hF.down.mul (.rad (b := fun _ => -(sign i:ℂ)) contDiff_const)⟩,fun z s => ?_⟩
  simp only [he, add_sub_cancel_right]
  cases i <;> simp [δ,t,sign]
  ring

def next (k : ℂ) (f : Space i) := (move k f).choose

theorem recurrence (hk : -1 < k.re) (f : Space i) (z : ℂ) (hz : 3 < z.re) :
    ind k (z+1) * initial k f z = initial k (next k f) (z+1) := by
  have hz₀ : 0 < z.re := by linarith
  have hz₁ : 0 < (z+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hf := f.property.2 z
  have hg := (next k f).property.2 (z+1)
  have hh := weak hk hz₀ hf.1 hf.2.1
  unfold initial M
  rw [← sub_eq_zero,← integral_const_mul,← integral_sub
    ((integrable hk hz₀ hf.1.continuous i).const_mul _) (integrable hk hz₁ hg.1.continuous i)]
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards [ae i] with s hs
  have hne := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
  rw [(move k f).choose_spec z s]
  simp only [weight,Complex.cpow_add _ _ hne,Complex.cpow_one,next]
  ring

def continued (k : ℂ) (f : Space i) := Glue.continued (initial k) (next k) (ind k) f

theorem meromorphic (hk : -1 < k.re) (f : Space i) : Meromorphic (continued k f) :=
  Glue.meromorphic _ _ _ (analytic hk) (entire k) (nz hk (by norm_num)) (recurrence hk) f

theorem pole (hk : -1 < k.re) (f : Space i) (h : ¬AnalyticAt ℂ (continued k f) z) :
    ∃ j : ℕ, ind k (z+j+1) = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-z.re)
  obtain ⟨j,_,hj⟩ := CommonDen.candidate _ _ _ (analytic hk) (entire k) (recurrence hk)
    n z (by linarith) f h
  exact ⟨j,hj⟩

end Cue.EdgeRec
