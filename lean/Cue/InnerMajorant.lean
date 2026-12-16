import Cue.InnerExpansion

/-!
# Parameter-uniform estimates with a compact spatial cutoff

Because the integration is localized, the upper bound on Re w from
the uncut half-plane model is unnecessary. The majorant works uniformly
on compact sets in Re k > -1, Re w > 0.
-/
noncomputable section
namespace Cue.InnerMajorant
open InnerExpansion InnerFactor MeasureTheory Set Filter Mellin
open scoped Topology

abbrev Param := ℂ × ℂ
def Domain : Set Param := {p | -1 < p.1.re ∧ 0 < p.2.re}

private theorem power_bound {x c t B : ℝ} (h : 0 < x) (hh : x ≤ 100)
    (hc : c ≤ t) (ht : t ≤ B) :
    x^t ≤ (100:ℝ)^(B-c)*x^c := by
  have h₁ := Real.rpow_le_rpow h.le hh (sub_nonneg.mpr hc)
  calc
    x^t = x^(t-c)*x^c := by rw [← Real.rpow_add h,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₁.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))) (by positivity)

variable {K : Set Param} {σ : ℝ}
theorem bound (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain) :
    ∃ g : Z → ℝ, Integrable g halfPlane ∧ (∀ z, 0 ≤ g z) ∧
      ∀ p ∈ K, ∀ᵐ z ∂halfPlane, z ∈ region → ‖fixed σ p.1 p.2 z‖ ≤ g z := by
  by_cases hn : K.Nonempty
  case neg => exact ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,fun p hp => (hn ⟨p,hp⟩).elim⟩
  obtain ⟨p₀,hp₀,hk'⟩ := hK.exists_isMinOn hn (Complex.continuous_re.comp continuous_fst).continuousOn
  obtain ⟨p₁,hp₁,hw'⟩ := hK.exists_isMinOn hn (Complex.continuous_re.comp continuous_snd).continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id' K)
  let c := min p₀.1.re (-3/4)
  let t := min p₁.2.re (1/4)
  have hk : -1 < (c:ℂ).re := by
    rw [Complex.ofReal_re]
    exact lt_min (hd hp₀).1 (by norm_num)
  have hw : 0 < (t:ℂ).re := by
    rw [Complex.ofReal_re]
    exact lt_min (hd hp₁).2 (by norm_num)
  have ht : (t:ℂ).re < -2*(c:ℂ).re-1 := by
    simp only [Complex.ofReal_re]
    linarith [show c ≤ -3/4 from min_le_right _ _,show t ≤ 1/4 from min_le_right _ _]
  let M := (100:ℝ)^((B-1)-(t-1)) * (100:ℝ)^(B-c)
  refine ⟨fun z => M * ‖fixed σ (c:ℂ) (t:ℂ) z‖,
    (fixed_integrable hs hk hw ht).norm.const_mul M,fun _ => by unfold M; positivity,?_⟩
  intro p hp
  have hc : c ≤ p.1.re := (min_le_left _ _).trans (hk' hp)
  have hw₀ : t ≤ p.2.re := (min_le_left _ _).trans (hw' hp)
  have hb := norm_prod_le_iff.mp (hB p hp)
  have hp₁' := (Complex.re_le_norm p.1).trans hb.1
  have hp₂' := (Complex.re_le_norm p.2).trans hb.2
  filter_upwards [ConeMajorant.almost σ] with z hz
  intro hy
  have h₁ : z.1 ≤ 100 := by linarith [hy.1.2]
  have h₂ : z.2^2+(1+σ*z.1)^2 ≤ 100 := by
    have h₃ : z.2^2 ≤ 16 := by nlinarith [hy.2.1,hy.2.2]
    rcases hs with rfl|rfl <;> nlinarith [hy.1.2,hz.1]
  simp only [fixed,scaledKernel,fibre,one_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hz.1, Complex.norm_cpow_eq_rpow_re_of_pos hz.2,
    Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  refine (mul_le_mul (power_bound hz.1 h₁ (show t-1 ≤ p.2.re-1 by linarith)
    (show p.2.re-1 ≤ B-1 by linarith)) (power_bound hz.2 h₂ hc hp₁')
    (Real.rpow_nonneg hz.2.le _) (mul_nonneg (by positivity) (Real.rpow_nonneg hz.1.le _))).trans_eq ?_
  unfold M
  ring

theorem localized {g : Z → ℝ} (hi : Integrable g halfPlane) (hg : ∀ z, 0 ≤ g z)
    {k w : ℂ} (hb : ∀ᵐ z ∂halfPlane, z ∈ region → ‖fixed σ k w z‖ ≤ g z) :
    Integrable (region.indicator (fixed σ k w)) halfPlane := by
  have hm : Measurable (fixed σ k w) := by unfold fixed scaledKernel fibre; fun_prop
  refine hi.mono' (hm.indicator compact_region.measurableSet).aestronglyMeasurable ?_
  filter_upwards [hb] with z hz
  by_cases h : z ∈ region
  · rw [indicator_of_mem h]
    exact hz h
  rw [indicator_of_notMem h,norm_zero]
  exact hg z

end Cue.InnerMajorant
