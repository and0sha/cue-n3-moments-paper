import Cue.Landau

/-! # A local version of the positivity principle
Only a disk of holomorphy reaching the desired exponent is required. -/
noncomputable section
namespace Cue.BasisLandau
open MeasureTheory Set Metric Filter
open scoped Topology
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem disk {P V : α → ℝ} {G : ℂ → ℂ} {D : ℝ}
    (hp : Measurable P) (hv : Integrable V μ) (hv' : Measurable V)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hb : ∀ᵐ x ∂μ, 0 < P x ∧ Real.log (P x) ≤ D)
    (hg : ∀ k : ℂ, ‖1-k‖ < 2 → AnalyticAt ℂ G k)
    (he : ∀ k : ℂ, ‖1-k‖ < 1 → G k = ∫ x, (P x:ℂ)^k * (V x:ℂ) ∂μ)
    {b : ℝ} (hl : -1 < b) (hu : b ≤ 1) :
    Integrable (fun x => Real.exp (Real.log (P x) * b) * V x) μ := by
  let X (x : α) := D - Real.log (P x)
  let W (x : α) := Real.exp (-X x) * V x
  let F (z : ℂ) := Complex.exp ((z-1) * (D:ℂ)) * G (1-z)
  have hx : Measurable X := measurable_const.sub (Real.measurable_log.comp hp)
  have hw : Measurable W := (Real.measurable_exp.comp hx.neg).mul hv'
  have hi : Integrable (fun x => W x * Real.exp (X x)) μ := by
    simp only [W,mul_right_comm _ (V _), ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    exact hv
  have hf : DifferentiableOn ℂ F (ball 0 2) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hh : ‖1-(1-z)‖ < 2 := by simpa using hz
    exact ((show DifferentiableAt ℂ (fun y : ℂ => Complex.exp ((y-1) * (D:ℂ))) z by
      fun_prop).mul ((hg _ hh).differentiableAt.comp z
        (show DifferentiableAt ℂ (fun y : ℂ => 1-y) z by fun_prop))).differentiableWithinAt
  have hF (z : ℂ) (hz : ‖z‖ < 1) :
      F z = ∫ x, (W x:ℂ) * Complex.exp (z * X x) ∂μ := by
    have hh : ‖1-(1-z)‖ < 1 := by simpa using hz
    unfold F
    rw [he _ hh, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hb] with x h
    simp only [W,X,Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne'),
      ← Complex.ofReal_log h.1.le]
    rw [← mul_assoc,← Complex.exp_add,mul_right_comm _ (V x:ℂ),← Complex.exp_add]
    congr 2
    ring
  have ht := Landau.positive hw hx (hV.mono fun x h => mul_nonneg (Real.exp_pos _).le h)
    (hb.mono fun x h => sub_nonneg.mpr h.2) hi hf hF
    (t := 1-b) (by linarith) (by linarith)
  apply (ht.const_mul (Real.exp (D*b))).congr
  filter_upwards with x
  simp only [W,X]
  rw [mul_right_comm _ (V x),← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring


theorem scale {P V : α → ℝ} {G : ℂ → ℂ} {D d : ℝ} (hd : 0 < d)
    (hp : Measurable P) (hv : Integrable V μ) (hv' : Measurable V)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hb : ∀ᵐ x ∂μ, 0 < P x ∧ Real.log (P x) ≤ D)
    (hg : ∀ k : ℂ, ‖1-k‖ < 2 → AnalyticAt ℂ G k)
    (he : ∀ k : ℂ, ‖1-k‖ < 1 → G k = ∫ x, (P x:ℂ)^((d:ℂ)*k) * (V x:ℂ) ∂μ)
    {b : ℝ} (hl : -d < b) (hu : b ≤ 0) :
    Integrable (fun x => Real.exp (Real.log (P x) * b) * V x) μ := by
  have hp' : ∀ᵐ x ∂μ, 0 < P x ^ d ∧ Real.log (P x ^ d) ≤ d * D := by
    filter_upwards [hb] with x hx
    rw [Real.log_rpow hx.1]
    exact ⟨Real.rpow_pos_of_pos hx.1 _,mul_le_mul_of_nonneg_left hx.2 hd.le⟩
  have he' (z : ℂ) (hz : ‖1-z‖ < 1) :
      G z = ∫ x, ((P x ^ d:ℝ):ℂ)^z * (V x:ℂ) ∂μ := by
    rw [he z hz]
    apply integral_congr_ae
    filter_upwards [hb] with x hx
    rw [Complex.cpow_mul_ofReal_nonneg hx.1.le]
  apply (disk (hp.pow_const _) hv hv' hV hp' hg he'
    (b := b/d) (by rw [lt_div_iff₀ hd];linarith) (by rw [div_le_iff₀ hd];linarith)).congr
  filter_upwards [hb] with x hx
  rw [Real.log_rpow hx.1]
  congr 2
  field_simp

end Cue.BasisLandau
