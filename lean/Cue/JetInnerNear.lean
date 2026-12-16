import Cue.JetInnerFrozen

/-! Lipschitz control in v of the leading jet after clearing Mellin
denominators. The compact smooth amplitude need only be regular on the
zero section. -/
noncomputable section
namespace Cue.JetInnerNear

open Set Filter MeasureTheory InnerFactor IContActual IContBase IContNear IContExpansion
open scoped Topology ContDiff

variable {K : Set ℂ} {σ : ℝ} {k : ℂ} {b : Z} {R : Y → ℂ}

def left (b : Z) : Z := (b.1,0)

theorem left_mem (hb : b ∈ params) : left b ∈ params := ⟨hb.1,le_rfl,by norm_num [left]⟩

theorem lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hs : IsCompact S) {F : Z × X → ℂ}
    (hf : ∀ x ∈ params ×ˢ S, ContDiffAt ℝ ∞ F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ params, ∀ x ∈ S,
      ‖F (b,x) - F (left b,x)‖ ≤ C * b.2 := by
  have hc : IsCompact (params ×ˢ S) := (isCompact_Icc.prod isCompact_Icc).prod hs
  have hd : ContinuousOn (fderiv ℝ F) (params ×ˢ S) :=
    fun x hx => ((hf x hx).fderiv_right
      (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro b hb x hx
  let U := params ×ˢ {x}
  have hu : Convex ℝ U := ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_singleton x)
  have hi : U ⊆ params ×ˢ S := Set.prod_mono (Subset.refl _) (singleton_subset_iff.mpr hx)
  have hm := hu.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (fun y hy => (hf y (hi hy)).differentiableAt (by simp))
    (fun y hy => (hC y (hi hy)).trans (le_max_left _ (0:ℝ)))
    (show (left b,x) ∈ U from ⟨left_mem hb,rfl⟩) (show (b,x) ∈ U from ⟨hb,rfl⟩)
  simpa [Prod.norm_def,left,Real.norm_eq_abs,abs_of_nonneg hb.2.1,
    max_eq_right hb.2.1,max_eq_left hb.2.1] using hm

theorem estimate (h : Good R) (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < w.re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b ∈ params, ∀ w ∈ K,
      ‖coef R 0 b w - coef R 0 (left b) w‖ ≤ D*b.2 := by
  by_cases hn : K.Nonempty
  case neg => exact ⟨0,le_rfl,fun _ _ w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨s,hs,hle⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
  let g := fun z : Z => ‖(z.1:ℂ)^(s-1)‖
  have ig : IntegrableOn g strip := (int_power (hp s hs)).norm
  obtain ⟨δ,hδ,ht⟩ := h.smooth
  have hh : ∀ x ∈ params ×ˢ slab, ContDiffAt ℝ ∞ (fun p : Z × Z => R (0,p)) x :=
    fun x hx => (ht 0 ⟨le_rfl,hδ.le⟩ x.1 hx.1 x.2 hx.2.2).comp _
      (f := fun p : Z × Z => ((0:ℝ),p)) (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨C,hC,hb⟩ := lipschitz (isCompact_Icc.prod isCompact_Icc) hh
  obtain ⟨_,_,_,_,hj,_⟩ := smooth_jets h 0
  have hn' : 0 ≤ ∫ z in strip, g z := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ z in strip, g z)*C,mul_nonneg hn' hC,?_⟩
  intro b hB w hw
  have i₁ := int_weight (hj 0 b hB) (hp w hw)
  have i₂ := int_weight (hj 0 (left b) (left_mem hB)) (hp w hw)
  rw [coef,coef,← integral_sub i₁ i₂,mul_assoc,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (i₁.sub i₂).norm (ig.mul_const _)
  filter_upwards [ae_restrict_mem strip_measurable] with z hz
  have hx : z ∈ slab := ⟨Ioc_subset_Icc_self hz.1,hz.2⟩
  have hy : ‖(z.1:ℂ)^(w-1)‖ ≤ g z := by
    unfold g
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,
      Complex.sub_re,Complex.sub_re]
    exact Real.rpow_le_rpow_of_exponent_ge hz.1.1 hz.1.2 (sub_le_sub_right (hle hw) _)
  simp only [IContSplit.weight,Pi.sub_apply,jet,Function.iterate_zero_apply,
    Nat.factorial_zero,Nat.cast_one,div_one,← mul_sub,norm_mul]
  exact mul_le_mul hy (hb b hB z hx) (norm_nonneg _) (norm_nonneg _)

end Cue.JetInnerNear
