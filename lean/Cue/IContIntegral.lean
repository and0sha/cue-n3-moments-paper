import Cue.IContControl

/-! # Integrating the cleared remainder over both remaining cone variables -/
noncomputable section
namespace Cue.IContIntegral

open IContActual IContExpansion IContClear IContControl IContMeas InnerFactor
open Set Filter Mellin MeasureTheory
open scoped Topology ContDiff

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k : ℂ} {b : Z} {L : ℝ}

theorem local_integral (ho : IsOpen V) {T : ℂ → Z → ℂ} {g : Z → ℝ}
    (hm : ∀ w ∈ V, M L (T w))
    (hg : IntegrableOn g (Outer.corner L))
    (hd : ∀ᵐ x ∂volume.restrict (Outer.corner L), DifferentiableOn ℂ (fun w => T w x) V)
    (hb : ∀ᵐ x ∂volume.restrict (Outer.corner L), ∀ w ∈ V, ‖T w x‖ ≤ g x) :
    AnalyticOnNhd ℂ (fun w => ∫ x in Outer.corner L, T w x) V := by
  classical
  let S := fun w => if w ∈ V then T w else 0
  have he {w : ℂ} (hw : w ∈ V) : S w = T w := if_pos hw
  have hm' (w : ℂ) : M L (S w) := by
    by_cases hw : w ∈ V
    · rw [he hw]
      exact hm w hw
    simp only [S,if_neg hw]
    exact aestronglyMeasurable_zero
  have hd' : ∀ᵐ x ∂volume.restrict (Outer.corner L), DifferentiableOn ℂ (fun w => S w x) V :=
    hd.mono fun x hx => hx.congr (fun w hw => by rw [he hw])
  have hb' : ∀ᵐ x ∂volume.restrict (Outer.corner L), ∀ w ∈ V, ‖S w x‖ ≤ g x :=
    hb.mono fun x hx w hw => by rw [he hw]; exact hx w hw
  intro w hw
  apply (Outer.analytic_integral ho hm' hg hd' hb' w hw).congr
  filter_upwards [ho.mem_nhds hw] with z hz
  rw [he hz]

def cleared (H : Envelope) (σ : ℝ) (k : ℂ) (m N : ℕ) (L : ℝ) (w : ℂ) :=
  ∫ b in Outer.corner L, weighted H σ k m N w b

theorem integrate (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K)
    (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m)
    (n : ℕ) (hd : ∀ w ∈ K, 0 ≤ (Cone.d w k).re + n)
    (hr : ∀ w ∈ K, 0 ≤ (Cone.radial w k).re + n) :
    ∀ᶠ L : ℝ in 𝓝[>] 0,
      (∀ w ∈ K, IntegrableOn (weighted H σ k m (n+n) w) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (cleared H σ k m (n+n) L) V := by
  obtain ⟨C,hC,he⟩ := IContClear.uniform hH h hs hk hK m hp (n+n)
  have ha := IContControl.analytic hH h hs hk hK ho hi m hp
  filter_upwards [small (he.and ha),IContControl.measurable hH hs k m] with L hL hme
  have hfin : IntegrableOn (fun _ => C * 2^n) (Outer.corner L) := by
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hu : ∀ᵐ b ∂volume.restrict (Outer.corner L), ∀ w ∈ K,
      ‖weighted H σ k m (n+n) w b‖ ≤ C * 2^n := by
    filter_upwards [IContMeas.mem L] with b hx
    obtain ⟨hb,hq,_⟩ := hL b hx
    exact fun w hw => IContControl.bound (hd w hw) (hr w hw) hb hx.1.1 hx.2.1 hC (hq b hb w hw)
  constructor
  · intro w hw
    exact hfin.mono' (hme w (hp w hw) _) (hu.mono fun _ hb => hb w hw)
  apply local_integral ho (fun w hw => hme w (hp w (hi hw)) _) hfin _
    (hu.mono fun _ hb w hw => hb w (hi hw))
  filter_upwards [IContMeas.mem L] with b hx
  obtain ⟨hb,_,hq⟩ := hL b hx
  have hE : DifferentiableOn ℂ (fun w => error H σ k m (n+n) w b) V :=
    (hq b hb).differentiableOn.sub (DifferentiableOn.fun_sum fun j _ =>
      (coeff_analytic hH h hs hk hK ho hi m hp hb j).const_mul _)
  have har : DifferentiableOn ℂ (fun w => Cone.radial w k) V := by
    unfold Cone.radial
    fun_prop
  have hat : DifferentiableOn ℂ (fun w => Cone.d w k) V := by
    unfold Cone.d
    fun_prop
  exact ((har.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.1.1.ne'))).mul
    (differentiableOn_const (Real.sqrt (b.2*(2-b.2)):ℂ))).mul
    ((hat.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (mul_pos hx.1.1 hx.2.1).ne'))).mul hE)

end Cue.IContIntegral
