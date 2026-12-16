import Cue.MellinGamma

/-! Analyticity in the Mellin variable and nonvanishing of both split
models at the two scaled faces of Section 4.3. -/

noncomputable section
namespace Cue.Faces

open Complex Cue.Mellin Cue.Cone
open scoped Real

private theorem gamma_regular {w : ℂ} (h : ∀ n : ℕ, w ≠ -n) :
    AnalyticAt ℂ Gamma w := by
  have ht := (differentiable_one_div_Gamma.analyticAt w).inv
    (inv_ne_zero (Gamma_ne_zero h))
  change AnalyticAt ℂ (Gamma⁻¹)⁻¹ w at ht
  rwa [inv_inv] at ht

private theorem beta_regular {w : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (h₁ : AnalyticAt ℂ (fun t => Gamma (f t)) w)
    (h₂ : AnalyticAt ℂ (fun t => Gamma (g t)) w) :
    AnalyticAt ℂ (fun t => beta Gamma (f t) (g t)) w := by
  have hr := (differentiable_one_div_Gamma.analyticAt (f w + g w)).comp
    (f := f + g) (x := w) (hf.add hg)
  simp only [beta, div_eq_mul_inv]
  exact (h₁.mul h₂).mul hr

theorem regular {k : ℂ} (hk : Nonresonant k) (w : ℂ) (hw : w = w₂ k ∨ w = w₃ k ∨ w = w₄ k) :
    AnalyticAt ℂ (fun t => Jplus Gamma t (p k)) w ∧
    AnalyticAt ℂ (fun t => Jminus Gamma t (p k)) w := by
  have hw' : ∀ n : ℕ, w ≠ -n := by
    intro n
    obtain ⟨h₄, h₃, h₂⟩ := avoid_taylor hk (-(n : ℤ))
    rcases hw with rfl | rfl | rfl
    · simpa using h₂
    · simpa using h₃
    · simpa using h₄
  have hq : ∀ n : ℕ, 1 - w - p k ≠ -n := by
    intro n he
    have ht : d w k ≠ ((n : ℤ) : ℂ) := by
      obtain ⟨h₄, h₃, h₂⟩ := avoid_radial hk (n : ℤ)
      rcases hw with rfl | rfl | rfl
      · exact h₂
      · exact h₃
      · exact h₄
    apply ht
    unfold p at he
    unfold d
    push_cast
    linear_combination -he
  have h₁ : AnalyticAt ℂ (fun t : ℂ => t) w := analyticAt_id
  have h₂ : AnalyticAt ℂ (fun t : ℂ => 1 - t - p k) w :=
    (analyticAt_const.sub h₁).sub analyticAt_const
  have h₃ : AnalyticAt ℂ (fun _ : ℂ => p k) w := analyticAt_const
  have g₁ := gamma_regular hw'
  have g₂ : AnalyticAt ℂ (fun t => Gamma (1 - t - p k)) w :=
    (gamma_regular hq).comp (f := fun t => 1 - t - p k) (x := w) h₂
  exact ⟨beta_regular h₁ h₂ g₁ g₂, (beta_regular h₁ h₃ g₁ analyticAt_const).add
    (beta_regular h₂ h₃ g₂ analyticAt_const)⟩

/-- Neither side vanishes at the evaluation points. -/
theorem nonzero {k : ℂ} (hk : Nonresonant k) (w : ℂ) (hw : w = w₂ k ∨ w = w₃ k) :
    Jplus Gamma w (p k) ≠ 0 ∧ Jminus Gamma w (p k) ≠ 0 := by
  obtain ⟨hp₃, hp₂, h₃, h₂⟩ := gammaRatios hk
  have h := sine_p_ne hk
  rw [sine_p, sin_two_mul] at h
  have hc := (mul_ne_zero_iff.mp h).2
  have hs := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2
  rcases hw with rfl | rfl
  · refine ⟨(mul_ne_zero_iff.mp hp₂).2, ?_⟩
    intro he
    rw [he, mul_zero, zero_div, cot_eq_cos_div_sin] at h₂
    exact (neg_ne_zero.mpr (div_ne_zero hc hs)) h₂.symm
  · refine ⟨(mul_ne_zero_iff.mp hp₃).2, ?_⟩
    intro he
    rw [he, mul_zero, zero_div] at h₃
    exact (mul_ne_zero (by norm_num) hc) h₃.symm

end Cue.Faces
