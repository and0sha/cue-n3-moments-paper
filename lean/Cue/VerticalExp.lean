import Cue.VerticalSine

/-! # Periodic Liouville theorem allowing one sine of exponential growth
After division by the sine, the translated entire function has period
two and polynomial vertical growth. Its constant value must equal its
negative. -/
noncomputable section
namespace Cue.VerticalExp
open Set Complex Function VerticalSine
open scoped Real

variable {F : ℂ → ℂ} {z : ℂ} {C : ℝ} {N : ℕ}

theorem lower_pos (hz : 2 ≤ z.im) : 1 ≤ ‖sin z‖ ∧ Real.exp z.im ≤ 4 * ‖sin z‖ := by
  have h₁ : ‖exp (z*I)‖ ≤ 1 := by
    rw [norm_exp,mul_I_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : ‖exp (-z*I)‖ = Real.exp z.im := by rw [norm_exp,mul_I_re,neg_im,neg_neg]
  have h₃ := norm_sub_norm_le (exp (-z*I)) (exp (z*I))
  rw [sin,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,norm_I]
  constructor <;> linarith [Real.add_one_le_exp z.im]

theorem lower (hz : 1 ≤ |z.im|) :
    1 ≤ ‖S z‖ ∧ Real.exp (π*|z.im|) ≤ 4 * ‖S z‖ := by
  have ht : 2 ≤ π := by linarith [Real.one_le_pi_div_two]
  have he : |(z*(π:ℂ)).im| = π * |z.im| := by
    rw [mul_im,ofReal_im,mul_zero,zero_add,ofReal_re,abs_mul,abs_of_pos Real.pi_pos,mul_comm]
  have ha : 2 ≤ |(z*(π:ℂ)).im| := by
    rw [he]
    exact ht.trans (le_mul_of_one_le_right Real.pi_pos.le hz)
  unfold S
  rw [← he]
  rcases le_abs.mp ha with h|h
  · rw [abs_of_pos (by linarith : 0 < (z*(π:ℂ)).im)]
    exact lower_pos h
  · have hu := lower_pos (z := -(z*π)) (by rw [neg_im];linarith)
    rw [abs_of_neg (by linarith : (z*(π:ℂ)).im < 0)]
    simpa using hu

theorem control (hC : 0 ≤ C) (hp : Periodic F 1)
    (hg : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖F z‖ ≤ C * (1+|z.im|)^N * Real.exp (π*|z.im|))
    (hz : 1 ≤ |z.im|) : ‖quotient F z‖ ≤ (4*C+‖F 0‖)*(1+|z.im|)^N := by
  obtain ⟨w,he,hi,hl,hu⟩ := VerticalPeriod.strip hp z
  have hm := hg w hl hu (by rwa [hi])
  rw [he,hi] at hm
  obtain ⟨hs,ha⟩ := lower hz
  rw [← mul_le_mul_iff_left₀ (show 0 < ‖S z‖ by linarith),← norm_mul,identity hp,
    add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact hm.trans ((mul_le_mul_of_nonneg_left ha (by positivity :
      0 ≤ C * (1+|z.im|)^N)).trans (by ring_nf;exact le_rfl))
  · exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg z.im)) (n := N))).trans
      (le_mul_of_one_le_right (by positivity) hs)

theorem double (hd : Differentiable ℂ F) (hp : Periodic F 1) (hC : 0 ≤ C)
    (hg : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖F z‖ ≤ C * (1+|z.im|)^N * Real.exp (π*|z.im|)) :
    ∀ z : ℂ, 0 < z.re → quotient F z = 0 := by
  let G (z : ℂ) := quotient F (2*z)
  have ha : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    fun z _ => (analytic hd hp _).comp (f := fun w : ℂ => 2*w) (x := z)
      (analyticAt_const.mul analyticAt_id)
  have ht (z : ℂ) (_ : 0 < z.re) : G (z+1) = G z := by
    unfold G
    rw [show 2*(z+1) = 2*z+1+1 by ring,negative hp,negative hp,neg_neg]
  have h : ∀ z : ℂ, 0 < z.re → G z = G 1 := by
    apply VerticalLiouville.constant G ha ht
    refine ⟨(4*C+‖F 0‖)*2^N,N,by positivity,fun z _ _ hz => ?_⟩
    have he : |((2:ℂ)*z).im| = 2*|z.im| := by norm_num
    apply (control (z := 2*z) hC hp hg (by rw [he];linarith)).trans
    rw [he,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  intro z hz
  have h₁ := h (z/2) (by norm_num; linarith)
  have h₂ := h ((z+1)/2) (by norm_num; linarith)
  have he := h₁.trans h₂.symm
  unfold G at he
  rw [mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,negative hp] at he
  linear_combination he / 2

theorem constant (F : ℂ → ℂ) (ha : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z)
    (hg : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖F z‖ ≤ C * (1+|z.im|)^N * Real.exp (π*|z.im|)) : ∀ z : ℂ, 0 < z.re → F z = F 1 := by
  obtain ⟨hd,ht,he⟩ := VerticalPeriod.extend ha hp
  obtain ⟨C,N,hC,h⟩ := hg
  have hq := double hd ht (N := N) hC (fun z hl hu hi => by
    rw [he z (lt_of_lt_of_le zero_lt_one hl)]
    exact h z hl hu hi)
  intro z hz
  have hx := identity ht z
  rw [hq z hz,zero_mul,he z hz] at hx
  have hy := ht 0
  rw [zero_add,he 1 (by norm_num)] at hy
  exact (sub_eq_zero.mp hx.symm).trans hy.symm

end Cue.VerticalExp
