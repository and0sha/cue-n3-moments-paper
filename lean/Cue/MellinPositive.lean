import Cue.WallPhysical

/-! # Recovering ordinary convergence across the positive Mellin half-plane

For real k the moment with the wall cutoff is positive. A holomorphic
continuation on Re w > 0 therefore forces absolute convergence by the
positive Taylor coefficient argument. A pointwise majorization transfers
the conclusion to complex k, with no estimates on individual fibers
at exceptional radii. -/
noncomputable section
namespace Cue.MellinPositive
open ZeroLocus hiding D weight B
open WeylAE WallSmooth Torus MeasureTheory Filter Set Complex ResiduePhysical WeylCutoff
open scoped Real Topology

variable {i : Bool} {s t b : ℝ} {k w : ℂ}

theorem real_density (b s : ℝ) (a : Angles) :
    weight b s a = (‖weight b s a‖:ℂ) := by
  have hn : 0 ≤ B s a := sq_nonneg _
  rw [weight,D,← ofReal_cpow hn,← ofReal_mul,Complex.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hn b) (sq_nonneg _))]

def c : ℝ := (6*(2*π)^3)⁻¹

theorem c_pos : 0 < c := by unfold c; positivity

theorem positive_integral (b s : ℝ) :
    Physical.original b s = ((c * ∫ a in cube, ‖weight b s a‖ : ℝ):ℂ) := by
  have hc : normFactor = (c:ℂ) := by unfold normFactor c; push_cast; rfl
  change normFactor * (∫ a in cube, weight b s a) = _
  rw [hc,ofReal_mul,← integral_complex_ofReal]
  exact congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall (real_density b s)))

theorem positive (i : Bool) (b t : ℝ) :
    physical i χ b t = (‖physical i χ b t‖:ℂ) := by
  simp only [physical,Strip.physical,χ,positive_integral,← ofReal_mul]
  rw [Complex.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg c_pos.le (integral_nonneg fun _ => norm_nonneg _)))]

theorem norm_bound (k : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x:ℂ)^k‖ ≤ ‖(x:ℂ)^(k.re:ℂ)‖ := by
  rcases hx.eq_or_lt with h|h
  · subst x
    by_cases hk : k = 0
    · simp [hk]
    rw [ofReal_zero,zero_cpow hk,norm_zero]
    exact norm_nonneg _
  rw [norm_cpow_eq_rpow_re_of_pos h,norm_cpow_eq_rpow_re_of_pos h,ofReal_re]

theorem moment_bound (hk : -1 < k.re) (hs : Good s) :
    ‖Physical.original k s‖ ≤ ‖Physical.original k.re s‖ := by
  rw [positive_integral,Complex.norm_of_nonneg
    (mul_nonneg c_pos.le (integral_nonneg fun _ => norm_nonneg _))]
  change ‖normFactor * ∫ a in cube, weight k s a‖ ≤ _
  rw [norm_mul,show ‖normFactor‖ = c by
    rw [show normFactor = (c:ℂ) by unfold normFactor c; push_cast; rfl,
      Complex.norm_of_nonneg c_pos.le]]
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (hs k hk).1.norm (hs (k.re:ℂ) hk).1.norm fun a => ?_
  simp only [weight,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_bound k (show 0 ≤ B s a from sq_nonneg _)) (norm_nonneg _)

theorem dominates (i : Bool) (hk : -1 < k.re) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖physical i χ k t‖ ≤ ‖physical i χ k.re t‖ := by
  filter_upwards [ae_restrict_of_ae (WallPhysical.almost_good i),
    ae_restrict_mem measurableSet_Ioi] with t ht hpos
  by_cases h : 1/2 ≤ t
  · simp [physical,Strip.physical,WeylCutoff.away h]
  have hs : 0 < 1 + sign i * t := by
    have ht' : 0 < t := hpos
    cases i <;> norm_num [sign] <;> linarith
  simp only [physical,Strip.physical,norm_mul]
  exact mul_le_mul_of_nonneg_left (moment_bound hk (ht hs)) (norm_nonneg _)

def Extends (f : ℝ → ℂ) (G : ℂ → ℂ) :=
  (∀ w : ℂ, 0 < w.re → AnalyticAt ℂ G w) ∧ (∀ w : ℂ, 1 < w.re → G w = mellin f w)

theorem recover {G : ℂ → ℂ} (hb : -1 < b) (hg : Extends (physical i χ b) G)
    (hw : 0 < w.re) : MellinConvergent (physical i χ b) w := by
  by_cases h : 1 ≤ w.re
  · exact WeylCutoff.right _ hb h
  let f := physical i χ b
  let μ := volume.restrict (Ioi (0:ℝ))
  let P := fun t : ℝ => min t 1
  have hi : Integrable f μ := WeylCutoff.absolute _ hb
  have hm := hi.norm.aestronglyMeasurable
  let V := hm.mk _
  have he : ∀ᵐ t ∂μ, ‖f t‖ = V t := hm.ae_eq_mk
  have ha (z : ℂ) (hz : -1 < z.re) : AnalyticAt ℂ (fun z => G (z+1)) z :=
    (hg.1 (z+1) (by rw [add_re,one_re]; linarith)).comp
      (f := fun z => z+1) (analyticAt_id.add analyticAt_const)
  have hq (z : ℂ) (hz : 0 < z.re) :
      G (z+1) = ∫ t, (P t:ℂ)^z * (V t:ℂ) ∂μ := by
    rw [hg.2 _ (by rw [add_re,one_re]; linarith)]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    change (t:ℂ)^(z+1-1) • f t = _
    rw [smul_eq_mul,add_sub_cancel_right,← ht]
    by_cases ht' : t ≤ 1
    · rw [show P t = t from min_eq_left ht',← positive]
    · have h0 : f t = 0 := by
        simp [f,physical,Strip.physical,WeylCutoff.away (show 1/2 ≤ t by linarith)]
      simp [h0]
  have hv : ∀ᵐ t ∂μ, 0 ≤ V t := he.mono fun _ h => h ▸ norm_nonneg _
  have hp : ∀ᵐ t ∂μ, 0 < P t ∧ Real.log (P t) ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h' : 0 < P t := lt_min ht zero_lt_one
    exact ⟨h',Real.log_nonpos h'.le (min_le_right _ _)⟩
  have H := Landau.mellin (show Measurable P from measurable_id.min measurable_const)
    (hi.norm.congr he) hm.measurable_mk hv hp ha hq (b := w.re-1) (by linarith) (by linarith)
  apply H.mono' ((Complex.measurable_ofReal.pow measurable_const).aestronglyMeasurable.smul
    hi.aestronglyMeasurable)
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht hpos
  simp only [smul_eq_mul,norm_mul,← ht]
  by_cases ht' : t ≤ 1
  · rw [show P t = t from min_eq_left ht',norm_cpow_eq_rpow_re_of_pos (show 0 < t from hpos),
      sub_re,one_re,Real.rpow_def_of_pos hpos]
  · have h0 : f t = 0 := by
      simp [f,physical,Strip.physical,WeylCutoff.away (show 1/2 ≤ t by linarith)]
    simp [h0]

theorem transfer (hk : -1 < k.re) (hm : MellinConvergent (physical i χ k.re) w) :
    MellinConvergent (physical i χ k) w := by
  apply Integrable.mono (show Integrable (fun t : ℝ => (t:ℂ)^(w-1) • physical i χ k.re t)
    (volume.restrict (Ioi 0)) from hm)
  · exact ((Complex.measurable_ofReal.pow measurable_const).aestronglyMeasurable.smul
      (WeylCutoff.absolute i hk).aestronglyMeasurable)
  filter_upwards [dominates i hk] with t ht
  simp only [smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem full (hk : -1 < k.re)
    (h : ∃ G, Extends (physical i χ k.re) G) (hw : 0 < w.re) :
    MellinConvergent (physical i χ k) w :=
  transfer hk (recover hk h.choose_spec hw)

theorem analytic (hk : -1 < k.re)
    (h : ∃ G, Extends (physical i χ k.re) G) (hw : 0 < w.re) :
    AnalyticAt ℂ (mellin (physical i χ k)) w := by
  apply ResidueSampled.analytic_between (full hk h (w := (w.re/2:ℝ)) (by
    rw [ofReal_re]; linarith)) (full hk h (w := (w.re+1:ℝ)) (by rw [ofReal_re]; linarith))
  all_goals rw [ofReal_re]; linarith

theorem agrees {G : ℂ → ℂ} (hk : -1 < k.re)
    (h : ∃ F, Extends (physical i χ k.re) F) (hg : Extends (physical i χ k) G)
    (hw : 0 < w.re) : HasMellin (physical i χ k) w (G w) := by
  have hf : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hg.1
  refine ⟨full hk h hw,Eq.symm (hf.eqOn_of_preconnected_of_eventuallyEq
    (g := mellin (physical i χ k)) (fun _ hz => analytic hk h hz)
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
    (z₀ := 2) (show 0 < (2:ℂ).re by norm_num) ?_ hw)⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 1 < (2:ℂ).re by norm_num)] with z hz using hg.2 z hz

end Cue.MellinPositive
