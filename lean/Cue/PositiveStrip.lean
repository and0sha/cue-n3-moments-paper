import Cue.PrincipalCharts
import Cue.BasisLandau

/-! # A common exterior half-plane for the two remaining faces -/
noncomputable section
namespace Cue.PositiveStrip
open MeasureTheory Set Filter EdgeWeak Metric EdgeTranspose ResiduePhysical
open FirstTransfer EdgeData EdgeResidue WeylCutoff EdgeMellin
open scoped Topology
variable {k : ℂ}

open EdgeSeq EdgeRec

theorem bound (hk : k ∈ strip) :
    IntegrableOn (fun s => Physical.original k s * weight (sign false) 15 s) (I false) := by
  have h₀ := base false (k := ((0:ℝ):ℂ)) (by norm_num)
  have h₁ := FirstWeight.integrable (b := -6) (by norm_num)
  have hi := ((h₁.norm.add h₀.norm).add h₀.norm)
  apply hi.mono' ((FirstMoment.measurable _).mul
    ((wcont _ _).aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae false] with s hs
  have hw := wle (z := 15) hs (by norm_num)
  simp only [Pi.mul_apply,norm_mul,Pi.add_apply]
  apply (mul_le_mul_of_nonneg_right (FirstMoment.moment_bound hk.1 hk.2 hs)
      (norm_nonneg _)).trans
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add ?_ (mul_le_of_le_one_right (norm_nonneg _) hw))
    (mul_le_of_le_one_right (norm_nonneg _) hw)
  norm_num

theorem analytic_w (hk : k ∈ strip) (f : Space false) (z : ℂ) (hz : 15 < z.re) :
    AnalyticAt ℂ (initial k f) z := by
  let U := {x : ℂ | 15 < x.re} ∩ ball z 1
  have openU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have h := f.property.1
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := l false) (b := r false))).exists_bound_of_continuousOn h.joint.continuousOn
  refine Outer.analytic_integral (F := fun y s => Physical.original k s *
    (weight (sign false) y s * f.val y s)) openU
    (fun y => (FirstMoment.measurable k).mul (((wcont false y).mul
      (h.radial y).continuous.continuousOn).aestronglyMeasurable measurableSet_Ioo))
    ((bound hk).norm.mul_const C) ?_ ?_
    z ⟨hz,mem_ball_self zero_lt_one⟩
  · filter_upwards [ae false] with s hs
    have hn : (t (sign false) s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
    exact (differentiable_const _ |>.mul
      ((differentiable_id.const_cpow (.inl hn)).mul (h.parameter s))).differentiableOn
  · filter_upwards [ae false] with s hs
    intro y hy
    simp only [norm_mul,← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (hC (y,s) ⟨ball_subset_closedBall hy.2,Ioo_subset_Icc_self hs⟩) (by positivity) (by positivity)
    obtain ⟨ha,hb'⟩ := inside hs
    simp only [weight, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    apply Real.rpow_le_rpow_of_exponent_ge ha hb'.le
    norm_num
    linarith [show 15 < y.re from hy.1]

theorem numerator_w (hk : k ∈ strip) (n : ℕ) (w : ℂ) (hw : 15 < w.re + (n:ℝ)) :
    AnalyticAt ℂ (EdgeResidue.numerator false n k) w := by
  have h := analytic_w hk
    ((EdgeRec.next k)^[n+1] (EdgeMellin.profile false)) (w-1+((n+1:ℕ):ℂ)) (by
      rw [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
      push_cast
      linarith)
  exact h.comp (f := fun z => z-1+((n+1:ℕ):ℂ))
    ((analyticAt_id.sub analyticAt_const).add analyticAt_const)

theorem shift (hk : k ∈ strip) {w : ℂ} (hw : 16 < w.re) (n : ℕ) :
    CommonDen.denom (ind k) (n+1) (w-1) * mellin (physical false χ k) w =
      numerator false n k w := by
  have ha : AnalyticOnNhd ℂ
      (fun k => CommonDen.denom (ind k) (n+1) (w-1) * mellin (physical false χ k) w) strip :=
    fun k hk => ((denom_k _ _).analyticAt k).mul (original_k hk hw)
  have hb : AnalyticOnNhd ℂ (fun k => numerator false n k w) strip :=
    fun k hk => num_k (V := fun _ => w) (differentiable_const _) hk n
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb connected
    (show (-1/2:ℂ) ∈ strip by norm_num [strip]) _ hk
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show -1 < (-1/2:ℂ).re by norm_num)] with k hk
  exact finite hk (by linarith) n

end Cue.PositiveStrip
