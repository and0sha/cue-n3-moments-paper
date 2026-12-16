import Cue.JetInnerAverage

/-! Mixed bound on the first two jets of the regularized y endpoint. -/
noncomputable section
namespace Cue.JetInnerAverageNear

open Set Filter MeasureTheory InnerFactor IContActual IContNear IContExpansion JetInnerDifference
open scoped Topology ContDiff

variable {K : Set ℂ} {R : Y → ℂ}

def approx (F : ℕ → Z → ℂ) (b : Z) := F 0 b + ((b.1*b.2:ℝ):ℂ) * F 1 b

theorem estimate (h : Good R) (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < w.re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ K, ∀ a v : ℝ, 0 ≤ a → a ≤ 1/48 → 0 ≤ v → v ≤ 2 →
      Bound D (approx (fun j b => coef R j b w)) a v := by
  by_cases hn : K.Nonempty
  case neg => exact ⟨0,le_rfl,fun w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨s,hs,hle⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
  let g := fun z : Z => ‖(z.1:ℂ)^(s-1)‖
  have ig : IntegrableOn g strip := (int_power (hp s hs)).norm
  obtain ⟨δ,hδ,ht⟩ := h.smooth
  let H := fun p : Z × Z => approx (fun j b => jet R j b p.2) p.1
  have hh : ∀ p ∈ params ×ˢ slab, ContDiffAt ℝ ∞ H p := by
    intro p hp
    have hj (j : ℕ) : ContDiffAt ℝ ∞ (fun p : Z × Z => jet R j p.1 p.2) p :=
      ((InnerTaylor.iterAt (ht 0 ⟨le_rfl,hδ.le⟩ p.1 hp.1 p.2 hp.2.2) ((1,0):Y) j).comp _
        (f := fun y : Z × Z => ((0:ℝ),y)) (contDiffAt_const.prodMk contDiffAt_id)).div_const _
    exact (hj 0).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_fst.fst.mul contDiffAt_fst.snd)).mul (hj 1))
  obtain ⟨C,hC,hb⟩ := JetInnerDifference.estimate (isCompact_Icc.prod isCompact_Icc) hh
  obtain ⟨_,_,_,_,hj,_⟩ := smooth_jets h 0
  have hn' : 0 ≤ ∫ z in strip, g z := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ z in strip, g z)*C,mul_nonneg hn' hC,?_⟩
  intro w hw a v ha ha' hv hv'
  let T := fun b z : Z => (z.1:ℂ)^(w-1) * H (b,z)
  have ht' (b : Z) (hB : b ∈ params) :
      IntegrableOn (T b) strip ∧ (∫ z in strip, T b z) = approx (fun j b => coef R j b w) b := by
    have h₀ := int_weight (hj 0 b hB) (hp w hw)
    have h₁ := (int_weight (hj 1 b hB) (hp w hw)).const_mul ((b.1*b.2:ℝ):ℂ)
    have he : T b = fun z => IContSplit.weight w (jet R 0 b) z +
        ((b.1*b.2:ℝ):ℂ) * IContSplit.weight w (jet R 1 b) z := by
      funext z
      dsimp [T,H,approx,IContSplit.weight]
      ring
    rw [he]
    refine ⟨h₀.add h₁,?_⟩
    rw [integral_add h₀ h₁,integral_const_mul]
    rfl
  have hB : Bound ((∫ z in strip, g z)*C) (fun b => ∫ z in strip, T b z) a v := by
    apply JetInnerAverage.integrate ha ha' hv hv' (fun b hb => (ht' b hb).1) ig
    filter_upwards [ae_restrict_mem strip_measurable] with z hz
    have hx : z ∈ slab := ⟨Ioc_subset_Icc_self hz.1,hz.2⟩
    have hy : ‖(z.1:ℂ)^(w-1)‖ ≤ g z := by
      unfold g
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,
        Complex.sub_re,Complex.sub_re]
      exact Real.rpow_le_rpow_of_exponent_ge hz.1.1 hz.1.2 (sub_le_sub_right (hle hw) _)
    exact JetInnerAverage.mul (hb z hx a v ha ha' hv hv') hy
  apply JetInnerAverage.congr ha ha' hv hv' hB
  exact fun b hb => (ht' b hb).2

end Cue.JetInnerAverageNear
