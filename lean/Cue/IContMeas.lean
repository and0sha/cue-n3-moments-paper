import Cue.IContGlobal

/-! # Measurability after continuing the inner integral in w

The integration by parts representation is used on each half-plane. No
joint regularity of a meromorphic representative at a pole is assumed.
-/
noncomputable section
namespace Cue.IContMeas

open IContBase IContSplit IContActual IContNear IContExpansion IContDecomp InnerFactor
open Set Filter Mellin MeasureTheory
open scoped Topology ContDiff

variable {L : ℝ} {R : Y → ℂ} {H : Envelope} {σ : ℝ} {k : ℂ}

abbrev M (L : ℝ) (f : Z → ℂ) :=
  AEStronglyMeasurable f (volume.restrict (Outer.corner L))

theorem mem (L : ℝ) : ∀ᵐ b ∂volume.restrict (Outer.corner L), b ∈ Outer.corner L :=
  ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem small {P : ℝ → Prop} (hp : ∀ᶠ q in 𝓝[>] (0:ℝ), P q) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ b ∈ Outer.corner L, b ∈ params ∧ P (b.1*b.2) := by
  obtain ⟨δ,hδ,hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  filter_upwards [Icc_mem_nhdsGT (half_pos hδ),
    Icc_mem_nhdsGT (show (0:ℝ) < 1/48 by norm_num)] with L hL hL'
  exact fun _ hx =>
    ⟨⟨⟨by linarith [hx.1.1],hx.1.2.le.trans hL'.2⟩,hx.2.1.le,hx.2.2.le⟩,
      hq (show _ ∈ Ioc 0 δ from ⟨mul_pos hx.1.1 hx.2.1,
        (mul_le_mul_of_nonneg_left hx.2.2.le hx.1.1.le).trans
          (by linarith [hx.1.2,hL.2])⟩)⟩

theorem integral {F : Z → Z → ℂ}
    (h : ContinuousOn (Function.uncurry F) (Outer.corner L ×ˢ strip)) (w : ℂ) :
    M L (fun b => ∫ z in strip, weight w (F b) z) := by
  classical
  let S := Outer.corner L ×ˢ strip
  let G := S.piecewise (Function.uncurry F) (fun _ => 0)
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod strip_measurable
  have hG : Measurable G := h.measurable_piecewise continuousOn_const hS
  let T := fun b z : Z => (z.1:ℂ)^(w-1) * G (b,z)
  have hT : Measurable (Function.uncurry T) := Measurable.mul (by
    change Measurable (fun p : Z × Z => (p.2.1:ℂ)^(w-1))
    fun_prop) hG
  apply ((StronglyMeasurable.integral_prod_right (f := T) (ν := volume.restrict strip)
    hT.stronglyMeasurable).aestronglyMeasurable).congr
  filter_upwards [mem L] with b hb
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem strip_measurable] with z hz
  simp only [T,G,Set.piecewise,if_pos (show (b,z) ∈ S from ⟨hb,hz⟩),Function.uncurry,weight]

theorem value_meas (h : Good R) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ w : ℂ, 0 < w.re + m →
      M L (fun b => value R (b.1*b.2) b w) := by
  induction m generalizing R with
  | zero =>
    obtain ⟨δ,hδ,ht⟩ := h.smooth
    filter_upwards [small (h.row_smooth.and (Icc_mem_nhdsGT hδ))] with L hL
    intro w hw
    have hp : 0 < w.re := by simpa using hw
    have hc : ContinuousOn (Function.uncurry (fun b : Z => row R (b.1*b.2) b))
        (Outer.corner L ×ˢ strip) := by
      rintro ⟨b,z⟩ ⟨hb,hz⟩
      have hb' := hL b hb
      exact ((ht _ hb'.2.2 b hb'.1 z hz.2).continuousAt.comp
        (f := fun p : Z × Z => (p.1.1*p.1.2,p.1,p.2)) (by fun_prop)).continuousWithinAt
    exact (integral hc w).congr ((mem L).mono fun b hb =>
      (IContExpansion.eq ((hL b hb).2.1 b (hL b hb).1) hp).symm)
  | succ n ih =>
    filter_upwards [ih h.d,small h.parts] with L hL hL'
    intro w hw
    have he := hL (w+1) (by rw [Complex.add_re,Complex.one_re]; push_cast at hw; linarith)
    apply (he.neg.mul_const w⁻¹).congr
    filter_upwards [mem L] with b hb
    rw [(hL' b hb).2 b (hL' b hb).1 w,div_eq_mul_inv]
    rfl

theorem coeff_meas (h : Good R) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ (j : ℕ) (w : ℂ), M L (fun b => coeff m R j b w) := by
  induction m generalizing R with
  | zero =>
    obtain ⟨δ,hδ,ht⟩ := h.smooth
    filter_upwards [small (P := fun _ => True) (Eventually.of_forall fun _ => trivial)] with L hL
    intro j w
    unfold coeff coef
    apply integral
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    have h₁ := InnerTaylor.iterAt (ht 0 ⟨le_rfl,hδ.le⟩ b (hL b hb).1 z hz.2) ((1,0):Y) j
    exact ((h₁.continuousAt.comp (f := fun p : Z × Z => ((0:ℝ),p))
      (continuousAt_const.prodMk_nhds continuousAt_id)).div_const _).continuousWithinAt
  | succ n ih =>
    filter_upwards [ih h.d] with L hL
    exact fun j w => (hL j (w+1)).const_mul _

theorem both (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (k : ℂ) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ w : ℂ, 0 < w.re + m →
      M L (fun b => ac H σ k (b.1*b.2) b w) ∧
      ∀ j, M L (fun b => expansion H σ k m j b w) := by
  have hg := IContNear.good hH hs k
  filter_upwards [value_meas hg m,coeff_meas hg m,
    small (P := fun _ => True) (Eventually.of_forall fun _ => trivial)] with L hL hL' hb
  intro w hw
  let G : InnerParameters.Weight := fun p => far m H p.2
  have hG : ContDiff ℝ ∞ G := (smooth_far m hH).comp contDiff_snd
  constructor
  · apply ((hL w hw).add
      (InnerCorner.measurable_value hG σ (k,w+m)).aestronglyMeasurable).congr
    filter_upwards [mem L] with b hB
    exact (decompose h σ k _ (hb b hB).1 w m).symm
  exact fun j => (hL' j w).add
    (InnerCorner.measurable_coeff hG σ (k,w+m) j).aestronglyMeasurable

end Cue.IContMeas
