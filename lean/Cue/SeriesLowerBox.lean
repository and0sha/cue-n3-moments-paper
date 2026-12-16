import Cue.SeriesLowerCore

/-! # Nested angular boxes for the exterior Weyl integral

The inner intervals may depend on the preceding angles. We apply
one-dimensional monotonicity to the iterated integral, so no change of
variables or measurable selection is required. -/
noncomputable section
namespace Cue.SeriesLowerBox
open ZeroLocus hiding D
open FirstCenter FirstBound MeasureTheory Set Filter
open scoped Real

variable {k h t a b L M B : ℝ} {c d : ℝ → ℝ} {e f : ℝ → ℝ → ℝ}

def density (k h : ℝ) (p : Angles) :=
  ‖D (shifted h) p‖ ^ (2*k) * ‖V (shifted h) p‖^2

theorem nonneg (p : Angles) : 0 ≤ density k h p := by unfold density; positivity

theorem real_power (k h : ℝ) (p : Angles) :
    power k (shifted h) p = (density k h p : ℂ) := by
  unfold density power
  rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast_mul (norm_nonneg _),
    Complex.ofReal_mul, Complex.ofReal_cpow (sq_nonneg _)]

theorem d_pos (hh : 0 < h) (p : Angles) : 0 < ‖D (shifted h) p‖ := by
  apply norm_pos_iff.mpr
  have he (x : ℝ) : shifted h x = (h:ℂ) * scaled h (x/h) := by
    rw [scaled,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
    rfl
  have hm : D (shifted h) p = (h:ℂ)^2 *
      D (scaled h) (p.1/h,p.2.1/h,p.2.2/h) := by
    simp only [D,second,he]; ring
  rw [hm]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))
    (norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (distances (real_scaled hh) _).1)))

theorem cont (k : ℝ) (hh : 0 < h) : Continuous (density k h) := by
  have hc : Continuous (power k (shifted h)) := by
    have hh' : Continuous (shifted h) := by unfold shifted unit; fun_prop
    have hd : Continuous (D (shifted h)) := by unfold D second; fun_prop
    have hv : Continuous (V (shifted h)) := by unfold V gap; fun_prop
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (hv.norm.pow _))
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : D (shifted h) p ≠ 0 := norm_pos_iff.mp (d_pos hh p)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)))).comp (f := fun a => ‖D (shifted h) a‖^2)
        (hd.norm.pow _).continuousAt
  simpa only [Function.comp_def,real_power,Complex.ofReal_re] using
    Complex.continuous_re.comp hc

theorem c_pos : 0 < FirstCenter.C.re := by
  rw [show FirstCenter.C = (((6*(2*π)^3)⁻¹:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
  positivity

theorem integral (k : ℝ) (hh : 0 < h) :
    (Physical.original k ((1+h)^2)).re = FirstCenter.C.re *
      ∫ p in centered, density k h p := by
  rw [FirstCenter.equality _ _ hh,show power k (shifted h) =
    fun p => (density k h p:ℂ) from funext (real_power k h)]
  rw [integral_complex_ofReal, Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, mul_zero,sub_zero]

abbrev full := Icc (-π) π

theorem part {F : ℝ → ℝ} (hf : IntegrableOn F full)
    (hn : ∀ x, 0 ≤ F x) (hab : -π ≤ a ∧ a ≤ b ∧ b ≤ π)
    (he : ∀ x ∈ Icc a b, B ≤ F x) : (b-a) * B ≤ ∫ x in full, F x := by
  have hs : Icc a b ⊆ full := Icc_subset_Icc hab.1 hab.2.2
  have hi : IntegrableOn (fun _ => B) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h := setIntegral_mono_on hi (hf.mono_set hs) measurableSet_Icc he
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab.2.1),smul_eq_mul] at h
  exact h.trans (setIntegral_mono_set hf (Eventually.of_forall hn) (Eventually.of_forall
    fun _ hx => hs hx))

theorem box (hh : 0 < h) (he : (1+h)^2 = 1+t)
    (hab : -π ≤ a ∧ a ≤ b ∧ b ≤ π)
    (hcd : ∀ x ∈ Icc a b, -π ≤ c x ∧ c x ≤ d x ∧ d x ≤ π ∧ d x-c x = L)
    (hef : ∀ x ∈ Icc a b, ∀ y ∈ Icc (c x) (d x), -π ≤ e x y ∧ e x y ≤ f x y ∧
      f x y ≤ π ∧ f x y - e x y = M)
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc (c x) (d x), ∀ z ∈ Icc (e x y) (f x y),
      B ≤ ‖D (shifted h) (x,y,z)‖ ^ (2*k) * ‖V (shifted h) (x,y,z)‖^2) :
    FirstCenter.C.re * ((b-a) * (L * (M * B))) ≤ (Physical.original k (1+t)).re := by
  rw [← he, integral _ hh]
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  let F := density k h
  have hF : Continuous F := cont _ hh
  have hbox : centered = full ×ˢ (full ×ˢ full) := by
    ext p
    change ((-π ≤ p.1 ∧ -π ≤ p.2.1 ∧ -π ≤ p.2.2) ∧ p.1 ≤ π ∧ p.2.1 ≤ π ∧ p.2.2 ≤ π) ↔
      (-π ≤ p.1 ∧ p.1 ≤ π) ∧ (-π ≤ p.2.1 ∧ p.2.1 ≤ π) ∧ -π ≤ p.2.2 ∧ p.2.2 ≤ π
    tauto
  have H : IsCompact full := isCompact_Icc
  have h₁ := hF.continuousOn.integrableOn_compact (μ := volume.prod volume) (H.prod (H.prod H))
  rw [hbox,Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod _ h₁]
  rw [IntegrableOn,← Measure.prod_restrict] at h₁
  refine part h₁.integral_prod_left (fun _ => integral_nonneg fun _ => nonneg _) hab ?_
  intro x hx
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := hcd x hx
  have hy : Continuous (fun q : ℝ × ℝ => F (x,q)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have h₂ := hy.continuousOn.integrableOn_compact (μ := volume.prod volume) (H.prod H)
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ h₂,← hy₄]
  rw [IntegrableOn,← Measure.prod_restrict] at h₂
  refine part h₂.integral_prod_left (fun _ => integral_nonneg fun _ => nonneg _) ⟨hy₁,hy₂,hy₃⟩ ?_
  intro y hy'
  obtain ⟨hz₁,hz₂,hz₃,hz₄⟩ := hef x hx y hy'
  have hz : Continuous (fun z : ℝ => F (x,y,z)) :=
    hy.comp (continuous_const.prodMk continuous_id)
  rw [← hz₄]
  exact part (hz.continuousOn.integrableOn_compact H) (fun _ => nonneg _)
    ⟨hz₁,hz₂,hz₃⟩ (hbound x hx y hy')

end Cue.SeriesLowerBox
