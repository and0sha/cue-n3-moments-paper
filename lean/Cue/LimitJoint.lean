import Cue.LimitWall

/-! # One Mellin shift, with an open window across k = -1 -/
noncomputable section
namespace Cue.LimitJoint
open LimitWall MeasureTheory Set Filter EdgeWeak Metric EdgeTranspose ResiduePhysical
open EdgeFactors EdgeResidue
open scoped Topology

variable {k w : ℂ}

theorem joint {K V : ℂ → ℂ} {H : ℂ → ℝ → ℂ}
    (hK : Differentiable ℂ K) (hV : Differentiable ℂ V) (hH : ShiftTests.Good H)
    (hk : -33/32 < (K k).re) (hk' : (K k).re < b) (hz : -5/8 < (V k).re) :
    AnalyticAt ℂ (fun z => M false (K z) (V z) (H z)) k := by
  let U := (({z : ℂ | -33/32 < (K z).re} ∩ {z : ℂ | (K z).re < b}) ∩
    {z : ℂ | -5/8 < (V z).re}) ∩ ball k 1
  have ho : IsOpen U := (((isOpen_lt continuous_const (Complex.continuous_re.comp hK.continuous)).inter
    (isOpen_lt (Complex.continuous_re.comp hK.continuous) continuous_const)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hV.continuous))).inter isOpen_ball
  have hu : k ∈ U := ⟨⟨⟨hk,hk'⟩,hz⟩,mem_ball_self zero_lt_one⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k 1).prod (isCompact_Icc (a := l false) (b := r false))).exists_bound_of_continuousOn hH.joint.continuousOn
  let F (z : ℂ) (s : ℝ) := Physical.original (K z) s * (EdgeTranspose.weight
    (ResiduePhysical.sign false) (V z) s * H z s)
  classical
  let G (z : ℂ) := if z ∈ U then F z else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict (I false)) := by
    unfold G
    split
    · exact (FirstMoment.measurable (K z)).mul (((wcont false _).mul
        (hH.radial z).continuous.continuousOn).aestronglyMeasurable measurableSet_Ioo)
    exact aestronglyMeasurable_zero
  have hd : ∀ᵐ s ∂volume.restrict (I false), DifferentiableOn ℂ (fun z => G z s) U := by
    filter_upwards [ae false] with s hs
    have hh : DifferentiableOn ℂ (fun z => Physical.original (K z) s) U :=
      fun z hz => ((FirstMoment.analytic hs (K z)).differentiableAt.comp z (hK z)).differentiableWithinAt
    have hn := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
    refine (hh.mul ((hV.const_cpow (.inl hn)).mul (hH.parameter s)).differentiableOn).congr ?_
    intro z hz
    simp only [G,if_pos hz]
    rfl
  have hi := (major.const_mul mass).mul_const C
  have h : AnalyticAt ℂ (fun z => ∫ s in I false, G z s) k := by
    refine Outer.analytic_integral ho hm hi hd ?_ k hu
    filter_upwards [ae false] with s hs
    intro z hz
    simp only [G,if_pos hz,F,norm_mul]
    have hx : -5/8 < (V z).re := hz.1.2
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul (mul_le_mul (exterior hs hz.1.1.1 hz.1.1.2) ?_ (norm_nonneg _)
      (mul_nonneg nonneg (Real.rpow_nonneg (by linarith [show 0 < x s from (inside hs).1]) _)))
      (hC (z,s) ⟨ball_subset_closedBall hz.2,Ioo_subset_Icc_self hs⟩) (norm_nonneg _)
      (mul_nonneg (mul_nonneg nonneg (Real.rpow_nonneg (by linarith [show 0 < x s from (inside hs).1]) _))
        (Real.rpow_nonneg (inside hs).1.le _))
    rw [weight,Complex.norm_cpow_eq_rpow_re_of_pos (inside hs).1]
    exact Real.rpow_le_rpow_of_exponent_ge (inside hs).1 (inside hs).2.le (by linarith)
  apply h.congr
  filter_upwards [ho.mem_nhds hu] with z hz
  simp only [G,if_pos hz]
  rfl


def near (k : ℂ) := -33/32 < k.re ∧ k.re < b

theorem center : near (-1) := by norm_num [near,b]

theorem num_w (hk : near k) (hw : -5/8 < w.re) :
    AnalyticAt ℂ (numerator false 0 k) w := by
  let F := (EdgeRec.next k)^[0+1] (EdgeMellin.profile false)
  have h := joint (K := fun _ => k) (V := id) (differentiable_const _) differentiable_id
    F.property.1 hk.1 hk.2 hw
  unfold numerator
  simpa [EdgeRec.initial,F] using h

theorem num_k : AnalyticAt ℂ (fun z => numerator false 0 z (root .pair z)) (-1) := by
  let V := fun z => root .pair z-1
  have hv := (diff_root .pair).sub_const 1
  have h := joint (K := id) (V := fun z => V z + ((1:ℕ):ℂ)) (k := -1)
    differentiable_id (hv.add_const _) (EdgeParams.shifted false hv 1).1
    center.1 center.2 (by norm_num [V,root,Cone.w₂])
  exact h

end Cue.LimitJoint
