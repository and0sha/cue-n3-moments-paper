import Cue.EdgeMellin
import Cue.MellinPositive

/-! # Holomorphic dependence of shifted integrals along parameter curves
Dominate the angular moment between two real exponents. A third term
at zero treats the total convention for 0^0 pointwise. -/
noncomputable section
namespace Cue.EdgeJoint
open WeylAE Torus MeasureTheory Set Filter EdgeWeak Metric
open scoped Topology

variable {b c s : ℝ} {k : ℂ}

theorem bound {x : ℝ} (hx : 0 ≤ x) (hb : b < k.re) (hc : k.re < c) :
    ‖(x:ℂ)^k‖ ≤ ‖(x:ℂ)^(b:ℂ)‖ + ‖(x:ℂ)^(c:ℂ)‖ + ‖(x:ℂ)^(0:ℂ)‖ := by
  rcases hx.eq_or_lt with h|h
  · subst x
    by_cases hz : k = 0
    · rw [hz]; exact le_add_of_nonneg_left (by positivity)
    rw [Complex.ofReal_zero,Complex.zero_cpow hz,norm_zero]
    positivity
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos h,Complex.ofReal_re]
  rcases le_or_gt x 1 with h₁|h₁
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge h h₁ hb.le) (by positivity)
  exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h₁.le hc.le)

theorem moment_bound (hlo : -1 < b) (hb : b < k.re) (hc : k.re < c) (hs : Good s) :
    ‖Physical.original k s‖ ≤ ‖Physical.original b s‖ + ‖Physical.original c s‖ +
      ‖Physical.original (0:ℝ) s‖ := by
  have hreal (a : ℝ) : ‖Physical.original a s‖ = ‖WallSmooth.normFactor‖ *
      ∫ x in cube, ‖WallSmooth.weight a s x‖ := by
    rw [MellinPositive.positive_integral,Complex.norm_of_nonneg
      (mul_nonneg MellinPositive.c_pos.le (integral_nonneg fun _ => norm_nonneg _))]
    rw [show WallSmooth.normFactor = (MellinPositive.c:ℂ) by
      unfold WallSmooth.normFactor MellinPositive.c;push_cast;rfl,
      Complex.norm_of_nonneg MellinPositive.c_pos.le]
  rw [hreal b,hreal c,hreal 0,← mul_add,← mul_add]
  change ‖WallSmooth.normFactor * ∫ x in cube, WallSmooth.weight k s x‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  have hi (a : ℂ) (ha : -1 < a.re) :
      IntegrableOn (fun x => ‖WallSmooth.weight a s x‖) cube := (hs a ha).1.norm
  have h₁ := hi b hlo
  have h₂ := hi c (hlo.trans (hb.trans hc))
  have h₃ := hi (0:ℝ) (by norm_num)
  erw [← integral_add h₁ h₂,← integral_add (h₁.add h₂) h₃]
  apply integral_mono (hi k (hlo.trans hb)) ((h₁.add h₂).add h₃)
  intro x
  simp only [Pi.add_apply,WallSmooth.weight,norm_mul,Complex.ofReal_zero,← add_mul]
  exact mul_le_mul_of_nonneg_right (bound (show 0 ≤ B s x from sq_nonneg _) hb hc) (norm_nonneg _)

theorem joint (i : Bool) {V : ℂ → ℂ} {H : ℂ → ℝ → ℂ}
    (hV : Differentiable ℂ V) (hH : ShiftTests.Good H)
    (hk : -1 < k.re) (hz : 0 < (V k).re) :
    AnalyticAt ℂ (fun z => M i z (V z) (H z)) k := by
  obtain ⟨b,hb,hb'⟩ := exists_between hk
  let c := k.re+1
  have hc : k.re < c := lt_add_one _
  let U := (({z : ℂ | b < z.re} ∩ {z : ℂ | z.re < c}) ∩ {z : ℂ | 0 < (V z).re}) ∩
    ball k 1
  have ho : IsOpen U := (((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hV.continuous))).inter isOpen_ball
  have hu : k ∈ U := ⟨⟨⟨hb',hc⟩,hz⟩,mem_ball_self zero_lt_one⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k 1).prod (isCompact_Icc (a := l i) (b := r i))).exists_bound_of_continuousOn hH.joint.continuousOn
  let F (z : ℂ) (s : ℝ) := Physical.original z s * (EdgeTranspose.weight
    (ResiduePhysical.sign i) (V z) s * H z s)
  classical
  let G (z : ℂ) := if z ∈ U then F z else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict (I i)) := by
    unfold G
    split
    · rename_i h
      exact meas i (hb.trans h.1.1.1) _ (hH.radial z).continuous
    exact aestronglyMeasurable_zero
  have ha (s : ℝ) (hs : s ∈ I i) : 0 < s := (pos _).trans hs.1
  have hag : ∀ᵐ s ∂volume.restrict (I i), Good s :=
    ae_restrict_of_ae_restrict_of_subset (show I i ⊆ Ioi 0 from fun _ hs => ha _ hs) almost
  have hd : ∀ᵐ s ∂volume.restrict (I i), DifferentiableOn ℂ (fun z => G z s) U := by
    filter_upwards [ae i,hag] with s hs h
    have hh : DifferentiableOn ℂ (fun z => Physical.original z s) U :=
      fun z hz => (h z (hb.trans hz.1.1.1)).2.differentiableAt.differentiableWithinAt
    have hn := Complex.ofReal_ne_zero.mpr (inside hs).1.ne'
    refine (hh.mul ((hV.const_cpow (.inl hn)).mul (hH.parameter s)).differentiableOn).congr ?_
    intro z hz
    simp only [G,if_pos hz]
    rfl
  have hi := ((((base i (k := b) hb).norm.add
    (base i (k := c) (hk.trans hc)).norm).add (base i (k := (0:ℝ)) (by norm_num)).norm).mul_const C)
  have h : AnalyticAt ℂ (fun z => ∫ s in I i, G z s) k := by
    refine Outer.analytic_integral ho hm hi hd ?_ k hu
    filter_upwards [ae i,hag] with s hs h
    intro z hz
    simp only [G,if_pos hz,F,norm_mul,Pi.add_apply]
    exact mul_le_mul (moment_bound hb hz.1.1.1 hz.1.1.2 h)
      ((mul_le_of_le_one_left (norm_nonneg _) (wle hs hz.1.2)).trans
        (hC (z,s) ⟨ball_subset_closedBall hz.2,Ioo_subset_Icc_self hs⟩)) (by positivity)
          (by positivity)
  apply h.congr
  filter_upwards [ho.mem_nhds hu] with z hz
  simp only [G,if_pos hz]
  rfl

end Cue.EdgeJoint
