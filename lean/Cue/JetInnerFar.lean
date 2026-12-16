import Cue.JetInnerNear

/-! Bound the other part uniformly at the fixed singularity by using
the compact circle of directions in the transverse plane. -/
noncomputable section
namespace Cue.JetInnerFar

open Set Filter MeasureTheory Mellin InnerFactor InnerExpansion JetInnerNear
open scoped Topology ContDiff

variable {K : Set ℂ} {σ : ℝ} {k : ℂ} {H : Envelope}

theorem estimate (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < w.re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b ∈ params, ∀ w ∈ K,
      ‖coefficient H σ k w b 0 - coefficient H σ k w (left b) 0‖ ≤ D*b.2 := by
  let S := region ×ˢ circle
  have hs' : IsCompact S := by
    have he : Prod.snd '' box = S := by
      ext x
      refine ⟨?_,fun hx => ⟨(0,x),⟨JetInnerFrozen.origin,hx⟩,rfl⟩⟩
      rintro ⟨p,hp,rfl⟩
      exact hp.2
    rw [← he]
    exact compact_box.image continuous_snd
  let F := fun p : E => lift H σ k 0 (0,p)
  have hf : ∀ x ∈ params ×ˢ S, ContDiffAt ℝ ∞ F x :=
    fun p hp => (smooth_lift hH σ k 0 p hp.2.2).comp _
      (f := fun y : E => ((0:ℝ),y)) (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨C,hC,hb⟩ := lipschitz hs' hf
  have he (w : ℂ) (p : E) : jet H σ k w 0 p = F p := by
    simp only [F,jet,Function.iterate_zero_apply,lift,center_zero,Complex.ofReal_one,
      Complex.one_cpow]
  let P := fun w : ℂ => (k,w)
  obtain ⟨g,ig,hg,ht⟩ := InnerMajorant.bound hs
    (hK.image (show Continuous P from continuous_const.prodMk continuous_id))
    (by rintro _ ⟨w,hw,rfl⟩; exact ⟨hk,hp w hw⟩)
  have hn : 0 ≤ ∫ z, g z ∂halfPlane := integral_nonneg hg
  refine ⟨C*(∫ z, g z ∂halfPlane),mul_nonneg hC hn,?_⟩
  intro b hB w hw
  have hm := ht (P w) (mem_image_of_mem _ hw)
  have hi := InnerMajorant.localized ig hg hm
  have i₁ := term_integrable hH hi b 0
  have i₂ := term_integrable hH hi (left b) 0
  rw [coefficient,coefficient,Nat.factorial_zero,Nat.cast_one,div_one,div_one,
    ← integral_sub i₁ i₂,mul_right_comm,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (i₁.sub i₂).norm (ig.const_mul _)
  filter_upwards [hm,ConeMajorant.almost σ] with z hz hz'
  have hc := on_circle (show 0 < radius σ z from Real.sqrt_pos.mpr hz'.2)
  by_cases hr : z ∈ region
  · have h₁ : pull σ b z ∈ box := ⟨hB,hr,hc⟩
    have h₂ : pull σ (left b) z ∈ box := ⟨left_mem hB,hr,hc⟩
    simp only [term,Pi.sub_apply,indicator_of_mem h₁,indicator_of_mem h₂,P,he,
      ← sub_mul,norm_mul]
    exact mul_le_mul (hb b hB (z,dir σ z) ⟨hr,hc⟩) (hz hr) (norm_nonneg _)
      (mul_nonneg hC hB.2.1)
  have ho (b' : Z) : pull σ b' z ∉ box := fun h => hr h.2.1
  simp only [term,Pi.sub_apply,indicator_of_notMem (ho _),zero_mul,sub_zero,norm_zero]
  exact mul_nonneg (mul_nonneg hC hB.2.1) (hg z)

end Cue.JetInnerFar
