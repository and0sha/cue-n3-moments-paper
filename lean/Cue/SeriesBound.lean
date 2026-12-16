import Cue.SeriesJoint
import Cue.Laurent

/-! Uniform bounds on compact Mellin circles, for Taylor coefficient extraction. -/
noncomputable section
namespace Cue.SeriesBound
open WeylAE MeasureTheory Set Filter EdgeWeak Metric EdgeResidue
open scoped Topology

variable {k w p : ℂ} {n : ℕ}

theorem hol (i : Bool) (hk : -1 < k.re) (hn : 0 < w.re+n) :
    AnalyticAt ℂ (fun z => numerator i n z w) k := by
  have hv : Differentiable ℂ (fun _ : ℂ => w - 1) := differentiable_const _
  refine EdgeJoint.joint i (hv.add_const ((n+1:ℕ):ℂ)) (EdgeParams.shifted i hv (n+1)).1 hk ?_
  simp only [Complex.add_re, Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast
  linarith

theorem bound (i : Bool) (hk : -1 < k.re) (hp : p.re+n = 1) :
    ∃ (U : Set ℂ) (B : ℝ), IsOpen U ∧ k ∈ U ∧ (∀ z ∈ U, -1 < z.re) ∧
      ∀ z ∈ U, ∀ w ∈ closedBall p (1/2), ‖numerator i n z w‖ ≤ B := by
  obtain ⟨b,hb,hb'⟩ := exists_between hk
  let c := k.re+1
  have hc : k.re < c := lt_add_one _
  let U := ({z : ℂ | b < z.re} ∩ {z : ℂ | z.re < c}) ∩ ball k 1
  have ho : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter isOpen_ball
  have hu : k ∈ U := ⟨⟨hb',hc⟩,mem_ball_self zero_lt_one⟩
  have hh := SeriesJoint.shifted i (V := fun z => z.2-1)
    (continuous_snd.sub continuous_const) (n+1)
  obtain ⟨C,hC⟩ := (((isCompact_closedBall k 1).prod (isCompact_closedBall p (1/2))).prod
    (isCompact_Icc (a := l i) (b := r i))).exists_bound_of_continuousOn hh.cont.continuousOn
  have hi := ((((base i (k := b) hb).norm.add
    (base i (k := c) (hk.trans hc)).norm).add (base i (k := (0:ℝ)) (by norm_num)).norm).mul_const C)
  have hag : ∀ᵐ s ∂volume.restrict (I i), Good s :=
    ae_restrict_of_ae_restrict_of_subset (show I i ⊆ Ioi 0 from
      fun _ hs => (pos _).trans hs.1) almost
  refine ⟨U,∫ s in I i, (‖Physical.original b s‖ + ‖Physical.original c s‖ +
      ‖Physical.original (0:ℝ) s‖)*C,ho,hu,fun _ hz => hb.trans hz.1.1,fun z hz w hw => ?_⟩
  have hw' := (Complex.re_le_norm (p - w)).trans (by rw [← dist_eq_norm, dist_comm]; exact hw :
    ‖p-w‖ ≤ 1/2)
  rw [Complex.sub_re] at hw'
  have ht : 0 < (w-1+((n+1:ℕ):ℂ)).re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    push_cast
    linarith
  unfold numerator EdgeRec.initial M
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae i,hag] with s hs h
  simp only [norm_mul,Pi.add_apply]
  exact mul_le_mul (EdgeJoint.moment_bound hb hz.1.1 hz.1.2 h)
    ((mul_le_of_le_one_left (norm_nonneg _) (wle hs ht)).trans
      (hC ((z,w),s) ⟨⟨ball_subset_closedBall hz.2,hw⟩,Ioo_subset_Icc_self hs⟩)) (by positivity)
        (by positivity)

end Cue.SeriesBound
