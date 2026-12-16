import Cue.EdgeJoint

/-!
# Exterior Weyl integrals
For s > 1 every exponent is allowed in the angular integral.
-/
noncomputable section
namespace Cue.FirstMoment
open WeylAE Torus MeasureTheory Set Filter EdgeWeak ZeroLocus
open scoped Topology

variable {b c s : ℝ} {k : ℂ}

theorem exterior (hs : s ∈ I false) : 1 < s := by
  have h := (inside hs).1
  simp [EdgeSeq.t,ResiduePhysical.sign] at h
  linarith

theorem nz (hs : s ∈ I false) (x : Angles) : B s x ≠ 0 := by
  have hp : 1 < s := exterior hs
  let t := -Real.log s
  have ht : t < 0 := neg_neg_of_pos (Real.log_pos hp)
  have he : B (Real.exp (-t)) x = ‖A (t,x)‖^2 * Real.exp (-2*t) :=
    (Physical.weak_base (t,x)).symm
  rw [show Real.exp (-t) = s by unfold t;rw [neg_neg,Real.exp_log (by linarith)]] at he
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (A_ne ht))) (Real.exp_pos _).ne'

theorem angular (a : ℂ) (hs : s ∈ I false) : IntegrableOn (WallSmooth.weight a s) cube := by
  have hp := exterior hs
  have h := Physical.original_integrable (k := a) (t := -Real.log s)
    (Or.inr (neg_neg_of_pos (Real.log_pos hp)))
  rw [neg_neg,Real.exp_log (by linarith)] at h
  exact h

theorem analytic (hs : s ∈ I false) (a : ℂ) : AnalyticAt ℂ (fun z => Physical.original z s) a := by
  have hc : Continuous (B s) := by
    have he : B s = fun x => WallSmooth.base (s,x) :=
      funext fun x => (WallSmooth.base_eq (by linarith [exterior hs]) x).symm
    rw [he]
    exact WallSmooth.smooth_base.continuous.comp (continuous_const.prodMk continuous_id)
  exact analyticAt_const.mul (Haar.analytic_power (μ := volume) cube_compact hc
    (WallSmooth.smooth_D.continuous.continuousOn.integrableOn_compact cube_compact)
    (.inr fun x _ => nz hs x))

theorem measurable (k : ℂ) : AEStronglyMeasurable (Physical.original k)
    (volume.restrict (I false)) := by
  let f (p : Point) := Complex.exp ((Real.log (WallSmooth.base p) : ℂ)*k) * D p.2
  have hf : Measurable f :=
    (((Complex.measurable_ofReal.comp (Real.measurable_log.comp
      WallSmooth.smooth_base.continuous.measurable)).mul_const k).cexp.mul
        (WallSmooth.smooth_D.continuous.measurable.comp measurable_snd))
  have hm := StronglyMeasurable.integral_prod_right (ν := volume.restrict cube)
    (f := fun s a => f (s,a)) hf.stronglyMeasurable
  apply (hm.const_mul WallSmooth.normFactor).aestronglyMeasurable.congr
  filter_upwards [ae false] with s hs
  change WallSmooth.normFactor * (∫ x in cube, f (s,x)) =
    WallSmooth.normFactor * (∫ x in cube, WallSmooth.weight k s x)
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,WallSmooth.weight,WallSmooth.base_eq (show 1/2 ≤ s by linarith [exterior hs]),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (nz hs x)),
    Complex.ofReal_log (show 0 ≤ B s x from sq_nonneg _)]
theorem moment_bound (hb : b < k.re) (hc : k.re < c) (hs : s ∈ I false) :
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
  have hi (a : ℂ) : IntegrableOn (fun x => ‖WallSmooth.weight a s x‖) cube :=
    (angular a hs).norm
  have h₁ := hi b
  have h₂ := hi c
  have h₃ := hi (0:ℝ)
  erw [← integral_add h₁ h₂,← integral_add (h₁.add h₂) h₃]
  apply integral_mono (hi k) ((h₁.add h₂).add h₃)
  intro x
  simp only [Pi.add_apply,WallSmooth.weight,norm_mul,Complex.ofReal_zero,← add_mul]
  exact mul_le_mul_of_nonneg_right (EdgeJoint.bound (show 0 ≤ B s x from sq_nonneg _) hb hc) (norm_nonneg _)

end Cue.FirstMoment
