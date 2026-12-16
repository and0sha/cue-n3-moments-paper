import Cue.WallBoundary

/-! # Cancellation of the ordinary pole
Compare the interior cutoff transform to a dilated exterior transform.
The residue at zero cancels even at resonant parameters. -/
noncomputable section
namespace Cue.WallDifference
open Filter Complex Set MeasureTheory ResiduePhysical WeylCutoff Endpoint EdgeMellin Cone
open scoped Topology

variable {k w : ℂ}

def diff (k : ℂ) (t : ℝ) :=
  physical true χ k t - physical false χ k (4*t)

def shift (w : ℂ) := (4:ℂ)^(-w)

theorem shifted : Differentiable ℂ shift :=
  differentiable_id.neg.const_cpow (.inl (by norm_num))

theorem value (hk : -1 < k.re) (hw : 0 < w.re) :
    HasMellin (diff k) w (transform true k w - shift w * transform false k w) := by
  have hl := MellinWall.full true hk hw
  have hr := MellinWall.full false hk hw
  have h := hasMellin_sub hl.1 ((MellinConvergent.comp_mul_left (by norm_num : (0:ℝ) < 4)).mpr hr.1)
  rw [mellin_comp_mul_left _ _ (by norm_num : (0:ℝ) < 4),hl.2,hr.2,ofReal_ofNat,smul_eq_mul] at h
  exact h

def edge (k : ℂ) : ℝ := min 1 (2*k.re + 5/2)

theorem edge_pos (hk : -1 < k.re) : 0 < edge k := lt_min zero_lt_one (by linarith)

theorem regular (i : Bool) (hk : -1 < k.re) (hw : -edge k < w.re) (hne : w ≠ 0) :
    AnalyticAt ℂ (transform i k) w := by
  by_contra h
  have hh : edge k ≤ 1 := min_le_left _ _
  have he₁ : edge k ≤ 2*k.re+5/2 := min_le_right _ _
  obtain ⟨j,he⟩ := candidate hk h
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  rcases he with h|h|h|h
  · rcases j with _|m
    · exact hne (by simpa using h)
    · have ht := congrArg Complex.re h
      norm_num at ht
      linarith [Nat.cast_nonneg (α := ℝ) m]
  all_goals have ht := congrArg Complex.re h;norm_num [w₄,w₃,w₂] at ht;linarith

theorem extension (hk : -1 < k.re) :
    ∃ G : ℂ → ℂ, (∀ w : ℂ, -edge k < w.re → AnalyticAt ℂ G w) ∧
      (∀ w : ℂ, 0 < w.re → G w = mellin (diff k) w) := by
  obtain ⟨g,hg,h₁,he⟩ := WallBoundary.residue true hk
  obtain ⟨f,hf,h₂,he'⟩ := WallBoundary.residue false hk
  let H (w : ℂ) := g w - shift w * f w
  let D (w : ℂ) := transform true k w - shift w * transform false k w
  let G := Function.update D 0 (dslope H 0 0)
  have eq (w : ℂ) (hw : w ≠ 0) : G w = D w := Function.update_of_ne hw _ _
  have h₀ : H 0 = 0 := by simp [H,h₁,h₂,shift]
  refine ⟨G,?_,fun w hw => (eq w (by intro h; simp [h] at hw)).trans (value hk hw).2.symm⟩
  intro w hw
  by_cases h : w = 0
  · subst w
    have ha : AnalyticAt ℂ H 0 := hg.sub ((shifted.analyticAt _).mul hf)
    obtain ⟨p,hp⟩ := ha
    apply hp.has_fpower_series_dslope_fslope.analyticAt.congr
    rw [eventually_nhdsWithin_iff] at he he'
    filter_upwards [he,he'] with z hz hz'
    by_cases hu : z = 0
    · simp [hu,G]
    have hs := sub_smul_dslope H 0 z
    rw [h₀,sub_zero,smul_eq_mul,sub_zero] at hs
    rw [eq z hu]
    apply mul_left_cancel₀ hu
    rw [hs]
    unfold H D
    rw [hz hu,hz' hu]
    ring
  · have hd : AnalyticAt ℂ D w := (regular true hk hw h).sub
      ((shifted.analyticAt w).mul (regular false hk hw h))
    exact hd.congr ((eventually_ne_nhds h).mono fun z hz => (eq z hz).symm)

theorem small (hk : -1 < k.re)
    (hpos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), diff k t = (‖diff k t‖:ℂ))
    {α : ℝ} (ha : 0 < α) (ha' : α < edge k) :
    IntegrableOn (fun t : ℝ => t^(-1-α) * ‖diff k t‖) (Ioi 0) := by
  obtain ⟨G,hg,he⟩ := extension hk
  let μ := volume.restrict (Ioi (0:ℝ))
  have hp₀ := edge_pos hk
  let d := 1 + edge k
  have hd : 0 < d := by unfold d;linarith
  let P (t : ℝ) := min t 1 ^ d
  have hi : Integrable (diff k) μ := by
    have h := (value hk (w := 1) (by norm_num)).1
    simpa only [MellinConvergent,sub_self,cpow_zero,one_smul] using h
  have hm := hi.norm.aestronglyMeasurable
  let V := hm.mk _
  have hv : ∀ᵐ t ∂μ, ‖diff k t‖ = V t := hm.ae_eq_mk
  have hV : ∀ᵐ t ∂μ, 0 ≤ V t := hv.mono fun _ h => h ▸ norm_nonneg _
  have hp : ∀ᵐ t ∂μ, 0 < P t ∧ Real.log (P t) ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < min t 1 := lt_min ht zero_lt_one
    have hp' := Real.rpow_pos_of_pos h d
    exact ⟨hp',Real.log_nonpos hp'.le (Real.rpow_le_one h.le (min_le_right _ _) hd.le)⟩
  let u (z : ℂ) := 1 + (d:ℂ)*z
  have ha₁ (z : ℂ) (hz : -1 < z.re) : AnalyticAt ℂ (fun z => G (u z)) z :=
    (hg _ (by unfold u;simp only [add_re,mul_re,one_re,ofReal_re,ofReal_im,zero_mul,sub_zero];unfold d at *;nlinarith : -edge k < (u z).re)).comp
      (f := u) ((show Differentiable ℂ u by unfold u;fun_prop).analyticAt z)
  have away' (t : ℝ) (ht : ¬ t ≤ 1) : diff k t = 0 := by
    simp [diff,physical,Strip.physical,away (by linarith : 1/2 ≤ t),
      away (by linarith : 1/2 ≤ 4*t)]
  have he' (z : ℂ) (hz : 0 < z.re) :
      G (u z) = ∫ t, (P t:ℂ)^z * (V t:ℂ) ∂μ := by
    rw [he (u z) (by unfold u;simp only [add_re,mul_re,one_re,ofReal_re,ofReal_im,zero_mul,sub_zero];unfold d at *;nlinarith)]
    apply integral_congr_ae
    filter_upwards [hv,hpos,ae_restrict_mem measurableSet_Ioi] with t ht h ht'
    change (t:ℂ)^(u z-1) • diff k t = _
    rw [smul_eq_mul,← ht,← h]
    by_cases ht₁ : t ≤ 1
    · rw [show P t = t^d by unfold P;rw [min_eq_left ht₁],
        ← cpow_mul_ofReal_nonneg (le_of_lt ht')]
      simp [u]
    · simp [away' t ht₁]
  have H := Landau.mellin (show Measurable P from
    (measurable_id.min measurable_const).pow_const _)
    (hi.norm.congr hv) hm.measurable_mk hV hp ha₁ he'
    (b := (-1-α)/d) (by rw [lt_div_iff₀ hd];unfold d;linarith) (by rw [div_le_iff₀ hd];linarith)
  apply H.congr
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioi] with t ht ht'
  rw [← ht]
  by_cases h : t ≤ 1
  · unfold P
    rw [min_eq_left h,Real.log_rpow (show 0 < t from ht'),Real.rpow_def_of_pos ht']
    congr 2
    field_simp
  · simp [away' t h]

end Cue.WallDifference
