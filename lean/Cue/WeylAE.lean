import Cue.WeylStrip

/-! A single exceptional set of radii works for the entire half-plane. -/
noncomputable section
namespace Cue.WeylAE
open MeasureTheory Set Filter ZeroLocus Torus WeylBox WeylStrip

def B (s : ℝ) (a : Angles) := ‖deriv (Physical.Λ a) (Real.sqrt s : ℂ)‖^2
def D (a : Angles) : ℂ := ((‖Δ (0,a)‖^2 : ℝ) : ℂ)

def Good (s : ℝ) := ∀ k : ℂ, -1 < k.re →
    IntegrableOn (fun a => (B s a:ℂ)^k * D a) cube ∧
    AnalyticAt ℂ (fun z => Physical.original z s) k

theorem lower (k : ℂ) (hk : -1 < k.re) :
    ∀ᵐ t : ℝ, IntegrableOn (fun a => (B (rad t) a:ℂ)^k * D a) cube := by
  have hh : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Icc (-(n:ℝ)) (n:ℝ) →
      IntegrableOn (fun a => WeylBox.kernel k (t,a)) cube :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Icc).mp
      (slices (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n:ℝ) ≤ n) hk)
  filter_upwards [hh] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  apply ((ht n (abs_le.mp hn.le)).mul_const ((Real.exp (-2*t):ℂ)^k)).congr
  filter_upwards with a
  have he : B (rad t) a = base (t,a) * Real.exp (-2*t) := (Physical.weak_base (t,a)).symm
  rw [he,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg
    (show 0 ≤ base (t,a) from sq_nonneg _) (Real.exp_pos _).le]
  exact mul_right_comm _ _ _

theorem log_ae : ∀ᵐ t : ℝ, Good (rad t) := by
  let b (n : ℕ) : ℝ := -1 + 1 / ((n:ℝ)+1)
  have hlow : ∀ᵐ t : ℝ, ∀ n : ℕ,
      IntegrableOn (fun a => (B (rad t) a:ℂ)^(b n:ℂ) * D a) cube := by
    apply ae_all_iff.mpr
    exact fun n => lower _ (by rw [Complex.ofReal_re]; unfold b; exact lt_add_of_pos_right _ (by positivity))
  have hn := PairNextAE.nonzero
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [hlow,Measure.ae_ae_of_ae_prod hn] with t ht hne
  have he (a : Angles) : B (rad t) a = base (t,a) * Real.exp (-2*t) := (Physical.weak_base (t,a)).symm
  have hc : Continuous (B (rad t)) := by
    rw [funext he]
    exact (continuous_base.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hpos : ∀ᵐ a ∂volume.restrict cube, B (rad t) a ≠ 0 := by
    filter_upwards [ae_restrict_of_ae hne] with a ha
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (Real.exp_pos _).ne'
  intro k hk
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (show 0 < k.re + 1 by linarith)
  have hb : b n < k.re := by unfold b; linarith
  constructor
  · let f (a : Angles) := (B (rad t) a:ℂ)^(k-b n)
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun a =>
      (Complex.continuousAt_ofReal_cpow_const _ _
        (.inl (by rw [Complex.sub_re,Complex.ofReal_re]; linarith : 0 < (k-b n).re))).comp
          (f := B (rad t)) hc.continuousAt
    obtain ⟨C,hC⟩ := cube_compact.exists_bound_of_continuousOn hf.continuousOn
    apply ((ht n).bdd_mul hf.aestronglyMeasurable
      ((ae_restrict_mem cube_compact.measurableSet).mono fun a ha => hC a ha)).congr
    filter_upwards [hpos] with a ha
    rw [← mul_assoc]
    unfold f
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha), sub_add_cancel]
  · exact analyticAt_const.mul (Haar.analytic_above cube_compact hc
      (hpos.mono fun _ h => Or.inl h) (b n) (ht n) hb)

/-- The exceptional set is independent of k. -/
theorem almost : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Good s := by
  have hz : volume {t : ℝ | ¬ Good (rad t)} = 0 := ae_iff.mp log_ae
  have hd : Differentiable ℝ rad := by unfold rad; fun_prop
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn hz
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  apply measure_mono_null _ hi
  intro s hs
  obtain ⟨hp,hn⟩ := Classical.not_imp.mp hs
  have he : rad (-Real.log s) = s := by simp only [rad,neg_neg,Real.exp_log (show 0 < s from hp)]
  exact ⟨-Real.log s,show ¬Good (rad (-Real.log s)) by rwa [he],he⟩

end Cue.WeylAE
