import Cue.JetInnerControl
import Cue.JetInnerWeight

/-! The integrated moving inner kernel with a smooth radial factor.
After clearing only the Taylor lattice, its difference from the frozen
integral is holomorphic across the first scaled pole. -/
noncomputable section
namespace Cue.JetInnerIntegral

open JetInnerControl JetInnerFrozen InnerFactor IContClear IContControl IContMeas
open Set Filter MeasureTheory IContCorner IContExpansion Cone
open scoped Topology ContDiff

variable {K V : Set ℂ} {σ L : ℝ} {k w : ℂ} {b : Z} {g : Jets} {f : ℝ → ℂ}

def term (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (m : ℕ) (w : ℂ) (b : Z) :=
  f b.1 * weight k w b (err σ k m w b)

def integral (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (m : ℕ) (L : ℝ) (w : ℂ) :=
  ∫ b in Outer.corner L, term f σ k m w b

theorem measurable (hs : σ = 1 ∨ σ = -1) (k : ℂ) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ w : ℂ, 0 < w.re + m → ∀ {f : ℝ → ℂ}, Continuous f → M L (term f σ k m w) := by
  filter_upwards [IContControl.measurable (smooth k) hs k m] with L hL
  intro w hw f hf
  have hm : Measurable (fun b : Z => IContControl.weight k w b
      (G (kernel k) σ k m 0 0 w)) := by
    unfold IContControl.weight Outer.weighted
    fun_prop
  apply (hf.measurable.comp measurable_fst).aestronglyMeasurable.mul
  apply ((hL w hw 0).sub hm.aestronglyMeasurable).congr
  filter_upwards with b
  simp only [weighted,error,Finset.range_zero,Finset.sum_empty,sub_zero,
    Pi.sub_apply,weight,Outer.weighted,err,mul_sub]

theorem integrate (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) (hv : ∀ w ∈ K, 0 ≤ (w-w₂ k).re + 1/2) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, Continuous f → (∀ w ∈ V, IntegrableOn (term f σ k m w) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (integral f σ k m L) V := by
  obtain ⟨D,hD,hd⟩ := JetInnerControl.first hs hk hg hK ho hi m hp
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun w : ℂ => (w-w₂ k).re + 1/2) by fun_prop).continuousOn
  have ha := IContControl.analytic (smooth k) (supported k) hs hk hK ho hi m hp
  filter_upwards [hd,small ha,measurable hs k m] with L hL hL' hm
  intro f hf
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := -(1/48:ℝ)) (b := 1/48)).exists_bound_of_continuousOn
    hf.continuousOn
  have hfin := (JetInnerWeight.integrable D M L).const_mul (max P 0)
  have hu : ∀ᵐ b ∂volume.restrict (Outer.corner L), ∀ w ∈ V,
      ‖term f σ k m w b‖ ≤ max P 0 * JetInnerWeight.major D M b := by
    filter_upwards [IContMeas.mem L] with b hx
    have hb := (hL' b hx).1
    intro w hw
    have h₂ : (w-w₂ k).re + 1/2 ≤ M := (le_abs_self _).trans (hM w (hi hw))
    rw [term,norm_mul]
    exact mul_le_mul ((hP _ hb.1).trans (le_max_left _ _))
      (JetInnerWeight.estimate hk hD (hv w (hi hw)) h₂ hb hx.1.1 hx.2.1 (hL b hx w hw))
      (norm_nonneg _) (le_max_right _ _)
  constructor
  · intro w hw
    exact hfin.mono' (hm w (hp w (hi hw)) hf) (hu.mono fun _ hb => hb w hw)
  apply IContIntegral.local_integral ho (fun w hw => hm w (hp w (hi hw)) hf) hfin _ hu
  filter_upwards [IContMeas.mem L] with b hx
  obtain ⟨hb,hq⟩ := hL' b hx
  have hE : DifferentiableOn ℂ (fun w => err σ k m w b) V :=
    (hq b hb).differentiableOn.sub (coeff_analytic (smooth k) (supported k) hs hk hK ho hi m hp origin 0)
  have har : DifferentiableOn ℂ (fun w => Cone.radial w k) V := by
    unfold Cone.radial
    fun_prop
  have hat : DifferentiableOn ℂ (fun w => Cone.d w k) V := by
    unfold Cone.d
    fun_prop
  exact (((har.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.1.1.ne'))).mul
    (differentiableOn_const (Real.sqrt (b.2*(2-b.2)):ℂ))).mul
    ((hat.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (mul_pos hx.1.1 hx.2.1).ne'))).mul
      hE)).const_mul _

end Cue.JetInnerIntegral
