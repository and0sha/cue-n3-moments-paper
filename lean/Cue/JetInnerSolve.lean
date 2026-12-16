import Cue.JetInnerRadial

/-! The dyadic identity in the region of ordinary integration, and its
meromorphic quotient on a neighborhood of the radial face. -/
noncomputable section
namespace Cue.JetInnerSolve

open JetInnerDyadic JetInnerControl InnerFactor JetInnerIntegral JetInnerRadial Cone
open Set Filter MeasureTheory Endpoint
open scoped Topology ContDiff

variable {σ L : ℝ} {k w : ℂ} {f : ℝ → ℂ} {V : Set ℂ}

def factor (k w : ℂ) := (2:ℂ)^(w-w₂ k+1)

theorem factor_diff (k : ℂ) : Differentiable ℂ (factor k) :=
  fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl two_ne_zero)

theorem low (F : ℝ → ℂ) :
    (∫ v in Ioo 0 2, F (v/2)) = 2 * ∫ u in Ioo 0 1, F u := by
  have ht := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2) F
    (show (1/2:ℝ) ≠ 0 by norm_num)
  rw [mul_zero,show (1/2:ℝ)*2 = 1 by norm_num,
    intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,Complex.real_smul] at ht
  simpa [div_eq_mul_inv,mul_comm] using ht

theorem identity (h : IntegrableOn (term f σ k 4 w) (Outer.corner L))
    (hi : ∀ s, IntegrableOn (part s f σ k 4 w) (Outer.corner L)) :
    integralD false f σ k 4 L w - factor k w * integralD true f σ k 4 L w =
      (1-factor k w) * integral f σ k 4 L w := by
  let T := term f σ k 4 w
  let B := block f σ k 4 w
  let S := shell.indicator T
  have hd : (∫ b in Outer.corner L, T b - B b) =
      factor k w * ∫ b in Outer.corner L, T b - S b := by
    have hb : IntegrableOn (fun b => T b - B b) (Outer.corner L) := h.sub (hi false)
    have hs : IntegrableOn (fun b => T b - S b) (Outer.corner L) := h.sub (hi true)
    rw [Outer.corner,Measure.volume_eq_prod] at hb hs ⊢
    rw [setIntegral_prod _ hb,setIntegral_prod _ hs,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a _
    have he : (∫ v in Ioo 0 2, T (a,v) - S (a,v)) = ∫ v in Ioo 0 1, T (a,v) := by
      have ht : (∫ v in Ioo 0 2, (Ioo 0 1).indicator (fun v => T (a,v)) v) =
          ∫ v in Ioo 0 1, T (a,v) := by
        rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset
          (Ioo_subset_Ioo_right (by norm_num : (1:ℝ) ≤ 2))]
      rw [← ht]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      by_cases hv' : v < 1
      · rw [indicator_of_mem (show v ∈ Ioo 0 1 from ⟨hv.1,hv'⟩)]
        simp [S,indicator_of_notMem (show (a,v) ∉ shell from not_le.mpr hv')]
      simp [S,indicator_of_mem (show (a,v) ∈ shell from le_of_not_gt hv'),
        indicator_of_notMem (show v ∉ Ioo 0 1 from fun h => hv' h.2)]
    dsimp only
    rw [he]
    change (∫ v in Ioo 0 2, T (a,v) - (T (a,v) - (2:ℂ)^(w-w₂ k) * T (a,v/2))) = _
    simp only [sub_sub_cancel]
    rw [integral_const_mul,low (fun v => T (a,v)),factor,Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one,mul_assoc]
  have hb : IntegrableOn B (Outer.corner L) := hi false
  have hs : IntegrableOn S (Outer.corner L) := hi true
  have ht : IntegrableOn T (Outer.corner L) := h
  rw [integral_sub ht hb,integral_sub ht hs] at hd
  change (∫ b in Outer.corner L, B b) - factor k w * (∫ b in Outer.corner L, S b) =
    (1-factor k w) * (∫ b in Outer.corner L, T b)
  linear_combination -hd

def residual (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (L : ℝ) (w : ℂ) :=
  (IContClear.rise 4 w)⁻¹ *
    ((integralD false f σ k 4 L w - factor k w * integralD true f σ k 4 L w) /
      (1-factor k w))

theorem norm_factor (k w : ℂ) : ‖factor k w‖ = (2:ℝ)^(w-w₂ k+1).re := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<2 by norm_num) (w-w₂ k+1)

theorem factor_ne (hk : -1 < k.re) (hw : 0 < w.re) : 1-factor k w ≠ 0 := by
  have hh : 1 < ‖factor k w‖ := by
    rw [norm_factor]
    apply Real.one_lt_rpow (by norm_num)
    norm_num [w₂]
    linarith
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at hh
  exact lt_irrefl _ hh

theorem regular (hk : -1 < k.re) (hn : Nonresonant k) (hw : w₃ k ∈ V)
    (ha : ∀ s, AnalyticOnNhd ℂ (integralD s f σ k 4 L) V) :
    MeromorphicOn (residual f σ k L) V ∧ HasResidue (residual f σ k L) (w₃ k) 0 := by
  have h (z : ℂ) (hz : z ∈ V) := (ha false z hz).sub
    (((factor_diff k).analyticAt z).mul (ha true z hz))
  have hd (z : ℂ) : AnalyticAt ℂ (fun w => 1-factor k w) z :=
    analyticAt_const.sub ((factor_diff k).analyticAt z)
  have hr (z : ℂ) := (IContClear.diff 4).analyticAt z
  have ht : IContExpansion.regular (w₃ k) :=
    fun j => (ResidueTerms.Den.taylor j).nonzero hn (.inr (.inl rfl))
  have hh : ‖factor k (w₃ k)‖ < 1 := by
    rw [norm_factor]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    norm_num [w₂,w₃]
    linarith
  have he : 1 - factor k (w₃ k) ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hh
    exact lt_irrefl _ hh
  exact ⟨fun z hz => (hr z).meromorphicAt.inv.mul ((h z hz).meromorphicAt.div
    (hd z).meromorphicAt),zero_residue (((hr _).inv (IContCorner.nonzero 4 ht)).mul
      ((h _ hw).div (hd _) he))⟩

end Cue.JetInnerSolve
