import Cue.JetInnerFar

/-! Control the entire moving kernel after subtraction of just the
frozen leading coefficient. This is enough to pass the pair pole. -/
noncomputable section
namespace Cue.JetInnerControl

open JetInnerNear JetInnerFrozen InnerFactor IContActual IContClear IContControl
open Set Filter MeasureTheory IContCorner IContExpansion
open scoped Topology ContDiff

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k w : ℂ} {b : Z} {g : Jets}

abbrev kernel (k : ℂ) := InnerParameters.envelope InnerCutoff.bare (k,1)

theorem smooth (k : ℂ) : ContDiff ℝ ∞ (kernel k) :=
  InnerParameters.smooth_envelope InnerCutoff.smooth_bare (k,1)

theorem supported (k : ℂ) : InnerExpansion.Supported (kernel k) :=
  InnerCutoff.support (fun _ => 1) (k,1)

theorem estimate (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hK : IsCompact K) (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b ∈ params, ∀ w ∈ K,
      ‖G H σ k m 0 b w - G H σ k m 0 (left b) w‖ ≤ D*b.2 := by
  have hc : IsCompact ((fun w : ℂ => w + m) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hp' : ∀ z ∈ (fun w : ℂ => w + m) '' K, 0 < z.re := by
    rintro _ ⟨w,hw,rfl⟩
    simpa using hp w hw
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn (diff m).continuous.continuousOn
  obtain ⟨C,hC,h₁⟩ := JetInnerNear.estimate (gd (IContNear.good hH hs k) m) hc hp'
  obtain ⟨E,hE,h₂⟩ := JetInnerFar.estimate (IContDecomp.smooth_far m hH) hs hk hc hp'
  refine ⟨C+max P 0*E,by positivity,?_⟩
  intro b hb w hw
  simp only [G,B,add_sub_add_comm,← mul_sub,add_mul,mul_assoc (max P 0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact h₁ b hb (w+m) (mem_image_of_mem _ hw)
  rw [norm_mul]
  exact mul_le_mul ((hP w hw).trans (le_max_left _ _)) (h₂ b hb (w+m) (mem_image_of_mem _ hw))
    (norm_nonneg _) (le_max_right _ _)

theorem clear_eq (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (m : ℕ) (hp : 0 < w.re + m) (hw : IContExpansion.regular w) (hb : b ∈ params) :
    G (kernel k) σ k m 0 b w = rise m w * g 0 b w := by
  obtain ⟨_,hq⟩ := (IContClear.agree (smooth k) (supported k) hs k m).exists
  have ht : extendsJets (kernel k) σ k g := hg
  exact ((hq b hb w hw).2 0).trans (congrArg (fun z => rise m w * z)
    (IContIdentify.identify (smooth k) (supported k) hs hk hb m 0 (ht 0 b hb)
      (show w ∈ IContDomain.domain m from ⟨by linarith,hw⟩)))

theorem frozen (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) (hb : b ∈ params) (hw : w ∈ V) :
    G (kernel k) σ k m 0 (left b) w = G (kernel k) σ k m 0 0 w := by
  have h (x : Z) (hx : x ∈ params) := (coeff_analytic (smooth k) (supported k)
    hs hk hK ho hi m hp hx 0).continuousOn.continuousAt (ho.mem_nhds hw)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h _ (left_mem hb)).continuousWithinAt (s := {w}ᶜ)).tendsto
    ((h _ origin).continuousWithinAt (s := {w}ᶜ)).tendsto ?_
  filter_upwards [punctured w,eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hw)] with z hz hz'
  rw [clear_eq hs hk hg m (hp z (hi hz')) hz (left_mem hb),
    clear_eq hs hk hg m (hp z (hi hz')) hz origin,hg.face _ (left_mem hb) (.inr rfl) hz]

def err (σ : ℝ) (k : ℂ) (m : ℕ) (w : ℂ) (b : Z) :=
  F (kernel k) σ k m (b.1*b.2) b w - G (kernel k) σ k m 0 0 w

theorem first (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ b ∈ Outer.corner L, ∀ w ∈ V,
      ‖err σ k m w b‖ ≤ D*b.2 := by
  obtain ⟨C,hC,hc⟩ := IContClear.uniform (smooth k) (supported k) hs hk hK m hp 1
  obtain ⟨D,hD,hd⟩ := estimate (smooth k) hs hk hK m hp
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [IContMeas.small hc] with L hL
  intro b hx w hw
  obtain ⟨hb,hq⟩ := hL b hx
  have ht := hq b hb w (hi hw)
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,pow_one] at ht
  rw [err,← frozen hs hk hg hK ho hi m hp hb hw,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (G (kernel k) σ k m 0 b w) _).trans
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hx.2.1.le (by linarith [hb.1.2])) hC)) (hd b hb w (hi hw))

end Cue.JetInnerControl
