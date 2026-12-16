import Cue.JetInnerDyadic

/-! Holomorphy of the dyadically subtracted moving integral across
the radial face. The bound holds on a window meeting Re w > 0. -/
noncomputable section
namespace Cue.JetInnerRadial

open JetInnerDyadic JetInnerControl JetInnerFrozen InnerFactor JetInnerIntegral
open JetInnerFactor Cone IContMeas IContCorner Set Filter MeasureTheory
open scoped Topology ContDiff

variable {σ L ε : ℝ} {k w : ℂ} {b : Z} {f : ℝ → ℂ} {g : Jets} {K V : Set ℂ}

def shell := {b : Z | 1 ≤ b.2}

def part (s : Bool) (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (m : ℕ) (w : ℂ) :=
  if s then shell.indicator (term f σ k m w) else block f σ k m w

def integralD (s : Bool) (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (m : ℕ) (L : ℝ) (w : ℂ) :=
  ∫ b in Outer.corner L, part s f σ k m w b

theorem integrate (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ) (he : 0 < ε)
    (hp : ∀ w ∈ K, 0 < w.re + m)
    (ha : ∀ w ∈ K, -(1/2) ≤ (A k 0 w).re) (hv : ∀ w ∈ K, ε ≤ (w-w₂ k).re + 2) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, Continuous f → ∀ s : Bool,
      (∀ w ∈ V, IntegrableOn (part s f σ k m w) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (integralD s f σ k m L) V := by
  obtain ⟨D,hD,hd⟩ := JetInnerSecond.bound hs hk hg hK ho hi m hp
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun w : ℂ => (w-w₂ k).re + 2 - ε) by fun_prop).continuousOn
  have ha' := IContControl.analytic (smooth k) (supported k) hs hk hK ho hi m hp
  filter_upwards [hd,small ha',JetInnerIntegral.measurable hs k m,self_mem_nhdsWithin]
    with L hL hL' ht hl
  intro f hf s
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := -(1/48:ℝ)) (b := 1/48)).exists_bound_of_continuousOn
    hf.continuousOn
  have hfin := JetInnerDyadic.integrable he (L := L) hl M (3*D*P)
  have hm (w) (hw : w ∈ V) : IContMeas.M L (part s f σ k m w) := by
    have h := ht w (hp w (hi hw)) hf
    cases s
    · exact h.sub ((half_meas h).const_mul _)
    exact h.indicator (measurableSet_le measurable_const measurable_snd)
  have hu : ∀ᵐ b ∂volume.restrict (Outer.corner L), ∀ w ∈ V,
      ‖part s f σ k m w b‖ ≤ major ε M (3*D*P) b := by
    filter_upwards [IContMeas.mem L] with b hx
    have hb := (hL' b hx).1
    intro w hw
    have h₂ : (w-w₂ k).re + 2 - ε ≤ M := (le_abs_self _).trans (hM w (hi hw))
    obtain ⟨h₃,h₄⟩ := hL b hx w hw
    cases s
    · exact JetInnerDyadic.bound (hP b.1 hb.1) hx.1.1 (by linarith [hb.1.2])
        hx.2.1 hx.2.2.le hD (ha w (hi hw)) (hv w (hi hw)) h₂ h₃ h₄
    change ‖shell.indicator _ b‖ ≤ _
    by_cases h : b ∈ shell
    · rw [indicator_of_mem h]
      exact JetInnerDyadic.shell_bound (hP b.1 hb.1) hx.1.1 (by linarith [hb.1.2])
        hx.2.1 hx.2.2.le hD (ha w (hi hw)) (hv w (hi hw)) h₂ h₃ h
    rw [indicator_of_notMem h,norm_zero]
    exact (norm_nonneg _).trans (JetInnerDyadic.bound (m := m) (σ := σ) (hP b.1 hb.1) hx.1.1
      (by linarith [hb.1.2]) hx.2.1 hx.2.2.le hD (ha w (hi hw)) (hv w (hi hw)) h₂ h₃ h₄)
  constructor
  · intro w hw
    exact hfin.mono' (hm w hw) (hu.mono fun _ hb => hb w hw)
  apply IContIntegral.local_integral ho hm hfin _ hu
  have hh (b : Z) (hx : b ∈ Outer.corner L) :
      DifferentiableOn ℂ (fun w => term f σ k m w b) V := by
    obtain ⟨hb,hq⟩ := hL' b hx
    have hE : DifferentiableOn ℂ (fun w => err σ k m w b) V :=
      (hq b hb).differentiableOn.sub (IContControl.coeff_analytic (smooth k) (supported k) hs hk
        hK ho hi m hp origin 0)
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
  filter_upwards [IContMeas.mem L] with b hx
  have hpow : DifferentiableOn ℂ (fun w : ℂ => (2:ℂ)^(w-w₂ k)) V :=
    (show DifferentiableOn ℂ (fun w => w-w₂ k) V by fun_prop).const_cpow (.inl two_ne_zero)
  cases s
  · exact (hh b hx).sub (hpow.mul (hh _ (half_mem hx)))
  by_cases h : b ∈ shell
  · simpa only [part,if_true,indicator_of_mem h] using hh b hx
  simp only [part,if_true,indicator_of_notMem h]
  exact differentiableOn_const _

theorem window (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (ht : k.re < -1/2)
    (hn : Nonresonant k) :
    ∃ (V : Set ℂ) (z : ℂ), IsOpen V ∧ IsPreconnected V ∧ w₃ k ∈ V ∧ z ∈ V ∧
      0 < z.re ∧ z.re < -2*k.re-1 ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, Continuous f → ∀ s : Bool,
      (∀ w ∈ V, IntegrableOn (part s f σ k 4 w) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (integralD s f σ k 4 L) V ∧
      Endpoint.HasResidue (fun w => (IContClear.rise 4 w)⁻¹ * integralD s f σ k 4 L w)
        (w₃ k) 0 := by
  let ε := (-k.re-1/2)/2
  let x := -k.re-1/2
  let d := x-(w₃ k).re
  let z := w₃ k + (d:ℂ)
  have hd : 0 < d := by norm_num [d,x,w₃]; linarith
  have hz : z.re = x := by simp [z,d]
  have he : 0 < ε := by unfold ε; linarith
  have hr : 0 < d+ε := by linarith
  have hw : w₃ k ∈ Metric.ball z (d+ε) := by
    rw [Metric.mem_ball,dist_comm,dist_eq_norm,show z-w₃ k=(d:ℂ) by simp [z],
      Complex.norm_of_nonneg hd.le]
    linarith
  have hv : ∀ w ∈ Metric.closedBall z (d+ε), 0 < w.re + (4:ℕ) ∧
      -(1/2) ≤ (A k 0 w).re ∧ ε ≤ (w-w₂ k).re + 2 := by
    intro w h
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    have h' := (neg_le_abs (w-z).re).trans ((Complex.abs_re_le_norm _).trans h)
    rw [Complex.sub_re,hz] at h'
    norm_num [A,w₃,w₂,d,ε] at h' ⊢
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨g,hg,_,_⟩ := IContResult.moving hs hk
  have hm := integrate hs hk hg (isCompact_closedBall _ _) Metric.isOpen_ball
    Metric.ball_subset_closedBall 4 he (fun w h => (hv w h).1)
    (fun w h => (hv w h).2.1) (fun w h => (hv w h).2.2)
  refine ⟨_,z,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,hw,Metric.mem_ball_self hr,
    by rw [hz]; unfold x; linarith,by rw [hz]; unfold x; linarith,?_⟩
  filter_upwards [hm] with L hL
  intro f hf s
  obtain ⟨ha,hb⟩ := hL hf s
  have ht' : IContExpansion.regular (w₃ k) :=
    fun j => (ResidueTerms.Den.taylor j).nonzero hn (.inr (.inl rfl))
  exact ⟨ha,hb,Endpoint.zero_residue
    ((((IContClear.diff 4).analyticAt _).inv (nonzero 4 ht')).mul (hb _ hw))⟩

end Cue.JetInnerRadial
