import Cue.InnerParameters
import Cue.InnerMajorant

/-!
# Uniform expansion of the moving integral on exponent compacts

The cutoff is part of an arbitrary smooth envelope. Both the integration
domain of the original kernel and the unscaled angular variables are kept.
A common majorant controls the absolute integral of the Taylor error.
-/
noncomputable section
namespace Cue.InnerUniform

open InnerParameters InnerExpansion InnerFactor InnerMajorant InnerCenter MeasureTheory Set Filter Mellin
open scoped Topology ContDiff

variable {σ : ℝ} {K : Set Param} {H : Weight}

theorem absolute (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p)) (hs : σ = 1 ∨ σ = -1)
    (hK : IsCompact K) (hd : K ⊆ Domain) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ p ∈ K, ∀ b ∈ params,
      let k := p.1
      let w := p.2
      let W := envelope H p
      Integrable (raw W σ k w q b) halfPlane ∧
      Integrable (fun z => moved W σ k w b q z - poly W σ k w b N q z) halfPlane ∧
      (∫ z, ‖moved W σ k w b q z - poly W σ k w b N q z‖ ∂halfPlane) ≤ C*q^N ∧
      ‖(∫ z, raw W σ k w q b z ∂halfPlane) -
        ∑ j ∈ Finset.range N, (q:ℂ)^j * coefficient W σ k w b j‖ ≤ C*q^N := by
  obtain ⟨δ,M,hδ,hM,hT⟩ := InnerParameters.uniform hH σ hK N
  obtain ⟨ε,hε,he⟩ := regular σ
  obtain ⟨g,hg,hg₀,hb⟩ := InnerMajorant.bound hs hK hd
  let C := M * ∫ z, g z ∂halfPlane
  refine ⟨C,mul_nonneg hM (integral_nonneg hg₀),?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with q hq hq' hq''
  intro p hp b hB k w W
  have hw : ContDiff ℝ ∞ W := smooth_envelope hH p
  have hpos : 0 < q := hq
  have hreg := fun z hz => he b hB z hz q ⟨hpos.le,le_of_lt hq''⟩
  have hu : 1/2 < center σ q b.1 b.2 := (hreg (0,0) (by norm_num [region])).1
  have hi : Integrable (region.indicator (fixed σ k w)) halfPlane :=
    localized hg hg₀ (hb p hp)
  obtain ⟨hpoly,hval⟩ := polynomial hw hi b N q
  let f := fun z => moved W σ k w b q z - poly W σ k w b N q z
  have hle : ∀ᵐ z ∂halfPlane, ‖f z‖ ≤ M*q^N*g z := by
    filter_upwards [ConeMajorant.almost σ,hb p hp] with z hz hbg
    unfold f
    by_cases hx : z ∈ region
    · have hr : 0 < radius σ z := Real.sqrt_pos.mpr hz.2
      rw [InnerExpansion.inside hs hpos hx hz.1 hr hB (hreg z hx),norm_mul]
      exact mul_le_mul (hT p hp (pull σ b z) ⟨hB,hx,on_circle hr⟩ q ⟨hpos.le,le_of_lt hq'⟩)
        (hbg hx) (norm_nonneg _) (by positivity)
    obtain ⟨h₁,h₂⟩ := outside (h p hp) hB hz.1 hx hu k w N
    rw [h₁,h₂,sub_zero,norm_zero]
    exact mul_nonneg (by positivity) (hg₀ z)
  have hmaj := hg.const_mul (M*q^N)
  have hf : Integrable f halfPlane :=
    hmaj.mono' ((measurable_moved hw σ k w b q).aestronglyMeasurable.sub hpoly.aestronglyMeasurable) hle
  have h₁ : (∫ z, ‖f z‖ ∂halfPlane) ≤ C*q^N := by
    refine (integral_mono_ae hf.norm hmaj hle).trans_eq ?_
    rw [integral_const_mul]
    unfold C
    ring
  have hm : Integrable (moved W σ k w b q) halfPlane :=
    (hf.add hpoly).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  obtain ⟨hr,hr'⟩ := undo hw (lt_trans (by norm_num) hu) hm
  refine ⟨hr,hf,h₁,?_⟩
  rw [hr',← hval,← integral_sub hm hpoly]
  exact (norm_integral_le_integral_norm f).trans h₁

end Cue.InnerUniform
