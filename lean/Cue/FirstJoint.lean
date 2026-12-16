import Cue.FirstMoment
import Cue.EdgeResidue
import Cue.FirstWeight

/-! Holomorphy of exterior moments with extra vanishing at s = 1. -/
noncomputable section
namespace Cue.FirstJoint
open WeylAE Torus MeasureTheory Set Filter EdgeWeak Metric EdgeTranspose ResiduePhysical
open scoped Topology

variable {k : ℂ}

theorem joint {V : ℂ → ℂ} {H : ℂ → ℝ → ℂ}
    (hV : Differentiable ℂ V) (hH : ShiftTests.Good H)
    (hk : -6 < k.re) (hk' : k.re < 0) (hz : 15 < (V k).re) :
    AnalyticAt ℂ (fun z => M false z (V z) (H z)) k := by
  let b : ℝ := -6
  let c : ℝ := 0
  let U := (({z : ℂ | b < z.re} ∩ {z : ℂ | z.re < c}) ∩ {z : ℂ | 15 < (V z).re}) ∩
    ball k 1
  have ho : IsOpen U := (((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hV.continuous))).inter isOpen_ball
  have hu : k ∈ U := ⟨⟨⟨hk,hk'⟩,hz⟩,mem_ball_self zero_lt_one⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k 1).prod (isCompact_Icc (a := l false) (b := r false))).exists_bound_of_continuousOn hH.joint.continuousOn
  let F (z : ℂ) (s : ℝ) := Physical.original z s * (EdgeTranspose.weight
    (ResiduePhysical.sign false) (V z) s * H z s)
  classical
  let G (z : ℂ) := if z ∈ U then F z else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict (I false)) := by
    unfold G
    split
    · exact (FirstMoment.measurable z).mul (((wcont false _).mul
        (hH.radial z).continuous.continuousOn).aestronglyMeasurable measurableSet_Ioo)
    exact aestronglyMeasurable_zero
  have hd : ∀ᵐ s ∂volume.restrict (I false), DifferentiableOn ℂ (fun z => G z s) U := by
    filter_upwards [ae false] with s hs
    have hh : DifferentiableOn ℂ (fun z => Physical.original z s) U :=
      fun z hz => (FirstMoment.analytic hs z).differentiableAt.differentiableWithinAt
    have hn := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
    refine (hh.mul ((hV.const_cpow (.inl hn)).mul (hH.parameter s)).differentiableOn).congr ?_
    intro z hz
    simp only [G,if_pos hz]
    rfl
  have h₀ := base false (k := (c:ℂ)) (by norm_num [c])
  have h₁ := FirstWeight.integrable (b := b) (by norm_num [b])
  have hi := (((h₁.norm.add h₀.norm).add h₀.norm).mul_const C)
  have h : AnalyticAt ℂ (fun z => ∫ s in I false, G z s) k := by
    refine Outer.analytic_integral ho hm hi hd ?_ k hu
    filter_upwards [ae false] with s hs
    intro z hz
    simp only [G,if_pos hz,F,norm_mul,Pi.add_apply]
    have hx : 15 < (V z).re := hz.1.2
    have he : ‖weight (sign false) (V z) s‖ ≤ ‖weight (sign false) (-(4*(b:ℂ)+9)) s‖ := by
      obtain ⟨ha,hb⟩ := inside hs
      simp only [weight, Complex.norm_cpow_eq_rpow_re_of_pos ha]
      apply Real.rpow_le_rpow_of_exponent_ge ha hb.le
      norm_num [b]
      linarith
    have hw := wle (z := V z) hs (by linarith)
    rw [← mul_assoc]
    refine mul_le_mul ?_ (hC (z,s) ⟨ball_subset_closedBall hz.2,Ioo_subset_Icc_self hs⟩)
      (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_right (FirstMoment.moment_bound hz.1.1.1 hz.1.1.2 hs)
      (norm_nonneg _)).trans
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      (mul_le_of_le_one_right (norm_nonneg _) hw))
      (mul_le_of_le_one_right (norm_nonneg _) hw)
  apply h.congr
  filter_upwards [ho.mem_nhds hu] with z hz
  simp only [G,if_pos hz]
  rfl

open EdgeSeq EdgeRec

theorem analytic_w {b : ℝ} (hb : b < -9/2) (f : Space false) (z : ℂ) (hz : -(4*b+9) < z.re) :
    AnalyticAt ℂ (initial b f) z := by
  let U := {x : ℂ | -(4*b+9) < x.re} ∩ ball z 1
  have openU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have h := f.property.1
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := l false) (b := r false))).exists_bound_of_continuousOn h.joint.continuousOn
  refine Outer.analytic_integral (F := fun y s => Physical.original b s *
    (weight (sign false) y s * f.val y s)) openU
    (fun y => (FirstMoment.measurable b).mul (((wcont false y).mul
      (h.radial y).continuous.continuousOn).aestronglyMeasurable measurableSet_Ioo))
    ((FirstWeight.integrable hb).norm.mul_const C) ?_ ?_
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
    linarith [show -(4*b+9) < y.re from hy.1]

theorem numerator_w (n : ℕ) (w : ℂ) (hw : 15 < w.re + (n:ℝ)) :
    AnalyticAt ℂ (EdgeResidue.numerator false n (-5)) w := by
  have h := analytic_w (b := -5) (by norm_num)
    ((EdgeRec.next (-5))^[n+1] (EdgeMellin.profile false)) (w-1+((n+1:ℕ):ℂ)) (by
      rw [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
      push_cast
      linarith)
  norm_num only [Complex.ofReal_neg,Complex.ofReal_ofNat] at h
  exact h.comp (f := fun z => z-1+((n+1:ℕ):ℂ))
    ((analyticAt_id.sub analyticAt_const).add analyticAt_const)

end Cue.FirstJoint
