import Cue.FirstWeight

/-! # Abelian limit at the first exterior Mellin pole

After the substitution x = t^y with y > 0 the rescaled Mellin integral is
an ordinary average of the bounded renormalized moment on the unit interval.
This uses only the one-sided leading asymptotic and the cutoff.
-/
noncomputable section
namespace Cue.FirstAbel

open Set Filter MeasureTheory Complex ResiduePhysical WeylCutoff
open scoped Topology

variable {g : ℝ → ℂ} {L : ℂ}

theorem rescale (hs : ∀ t : ℝ, 1 ≤ t → g t = 0) {y : ℝ} (hy : 0 < y) :
    (y:ℂ) * mellin g (y:ℂ) = ∫ x in Ioo (0:ℝ) 1, g (x ^ y⁻¹) := by
  have he : mellin (fun x : ℝ => g (x ^ y⁻¹)) 1 = (y:ℂ) * mellin g (y:ℂ) := by
    rw [mellin_comp_rpow,abs_of_pos (inv_pos.mpr hy),inv_inv,ofReal_inv,one_div,inv_inv,
      ← Complex.coe_smul,smul_eq_mul]
  rw [← he,mellin]
  simp only [sub_self,cpow_zero,one_smul]
  have hz (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) :
      (Ioi (0:ℝ)).indicator (fun x => g (x ^ y⁻¹)) x = 0 := by
    by_cases hp : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hp)]
      exact hs _ (Real.one_le_rpow (le_of_not_gt fun h => hx ⟨hp,h⟩) (by positivity))
    exact indicator_of_notMem hp _
  rw [← integral_indicator measurableSet_Ioi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx.1) _

theorem bound (hc : ContinuousOn g (Ioi 0)) (hl : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    ∃ C, ∀ x ∈ Ioo (0:ℝ) 1, ‖g x‖ ≤ C := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (hl.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc δ 1 ⊆ Ioi 0 from fun x hx => hδ.trans_le hx.1))
  refine ⟨max C (‖L‖+1),fun x hx => ?_⟩
  rcases le_or_gt δ x with h|h
  · exact (hC x ⟨h,hx.2.le⟩).trans (le_max_left _ _)
  exact (le_of_lt (he (show x ∈ Metric.ball 0 δ ∩ Ioi 0 from
    ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hx.1] using h,hx.1⟩))).trans (le_max_right _ _)

theorem mellin_limit (hc : ContinuousOn g (Ioi 0)) (hs : ∀ t : ℝ, 1 ≤ t → g t = 0)
    (hl : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun y : ℝ => (y:ℂ) * mellin g (y:ℂ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨C,hC⟩ := bound hc hl
  have h : Tendsto (fun y : ℝ => ∫ x in Ioo (0:ℝ) 1, g (x ^ y⁻¹)) (𝓝[>] 0)
      (𝓝 (∫ _ in Ioo (0:ℝ) 1, L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const measure_Ioo_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hc' : ContinuousOn (fun x : ℝ => g (x ^ y⁻¹)) (Ioo (0:ℝ) 1) := by
        refine hc.comp ?_ (fun x hx => Real.rpow_pos_of_pos hx.1 _)
        exact continuousOn_id.rpow_const (fun x hx => Or.inl hx.1.ne')
      exact hc'.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hC _ ⟨Real.rpow_pos_of_pos hx.1 _,
        Real.rpow_lt_one hx.1.le hx.2 (inv_pos.mpr hy)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply hl.comp (f := fun y : ℝ => x ^ y⁻¹)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
      (fun y => Real.rpow_pos_of_pos hx.1 _)⟩
    exact (tendsto_rpow_atTop_of_base_lt_one x (by linarith [hx.1]) hx.2).comp
      tendsto_inv_nhdsGT_zero
  rw [setIntegral_const,show volume.real (Ioo (0:ℝ) 1) = 1 by
    simp [measureReal_def,Real.volume_Ioo],one_smul] at h
  exact h.congr' (Eventually.mono self_mem_nhdsWithin fun y hy => (rescale hs hy).symm)

/-- The renormalized Mellin transform tends to the leading amplitude for
every complex k in the strict left half-plane of the exterior scaling proof. -/
theorem exterior {k : ℂ} (hk : k.re < -9/2) :
    Tendsto (fun y : ℝ => (y:ℂ) * mellin (physical false χ k) (-(4*k+9)+(y:ℂ)))
      (𝓝[>] 0) (𝓝 (FirstAsymptotic.amplitude k)) := by
  let g (t : ℝ) := (t:ℂ)^(-(4*k+9)) • physical false χ k t
  have hc : ContinuousOn g (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hm : ContinuousAt (fun s : ℝ => Physical.original k (1+s)) t :=
      (FirstWeight.continuous (show 1 < 1+t by linarith) k).comp
        (continuousAt_const.add continuousAt_id)
    have hp := Complex.continuousAt_ofReal_cpow_const t (-(4*k+9)) (.inr ht'.ne')
    simpa only [g,physical,Strip.physical,sign,Bool.false_eq_true,↓reduceIte,one_mul]
      using (hp.smul (smooth.continuous.continuousAt.mul hm)).continuousWithinAt
  have hs (t : ℝ) (ht : 1 ≤ t) : g t = 0 := by
    simp [g,physical,Strip.physical,away (by linarith : 1/2 ≤ t)]
  have hl : Tendsto g (𝓝[>] 0) (𝓝 (FirstAsymptotic.amplitude k)) := by
    refine (FirstAsymptotic.limit hk).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds near] with t ht
    simp [g,physical,Strip.physical,sign,ht]
  refine (mellin_limit hc hs hl).congr' ?_
  filter_upwards with y
  rw [show -(4*k+9)+(y:ℂ) = y+(-(4*k+9)) by ring,← mellin_cpow_smul]

theorem abel :
    Tendsto (fun y : ℝ => (y:ℂ) * mellin (physical false χ (-5)) (11+(y:ℂ)))
      (𝓝[>] 0) (𝓝 (FirstAsymptotic.amplitude (-5))) := by
  have h := exterior (k := -5) (by norm_num)
  norm_num at h
  exact h

end Cue.FirstAbel
