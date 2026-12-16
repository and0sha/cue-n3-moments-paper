import Cue.SeriesLowerBox

/-! # Bounds in the sector with two nearly opposite angles

Take x between √t and 2√t, y between -x and -x+t, and z between
1 and 3/2. There the first two shifted roots cancel to first order. -/
noncomputable section
namespace Cue.SeriesLowerPair
open FirstCenter FirstBound Complex Set SeriesLowerCore
open scoped Real

variable {h t x y z : ℝ}

theorem small (ht : 0 < t) (hs : 5 * Real.sqrt t ≤ 1) : t ≤ Real.sqrt t := by
  nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]

theorem upper (ht : 0 < t) (hh : 0 < h) (hht : h ≤ t) (hs : 5 * Real.sqrt t ≤ 1)
    (hx : x ∈ Icc (Real.sqrt t) (2*Real.sqrt t)) (hy : y ∈ Icc (-x) (-x+t)) (z : ℝ) :
    ‖D (shifted h) (x,y,z)‖ ≤ 943 * t := by
  have hl := small ht hs
  have ux : |x| ≤ 2 * Real.sqrt t := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have uy : |y| ≤ 2 * Real.sqrt t := abs_le.mpr
    ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
  have ha := shift_bound ht hh hht (x := x) (by linarith) hs
  have hb := shift_bound ht hh hht (x := y) (by linarith) hs
  have first (u : ℝ) (hu : |u| ≤ 2 * Real.sqrt t)
      (hv : ‖shifted h u + I * u‖ ≤ 26 * t) :
      ‖shifted h u‖ ≤ 28 * Real.sqrt t := by
    have h₁ := norm_sub_le (shifted h u + I * u) (I * u)
    rw [add_sub_cancel_right,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs] at h₁
    linarith
  have hsum : ‖shifted h x + shifted h y‖ ≤ 53 * t := by
    have hu : |x+y| ≤ t := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    rw [show shifted h x + shifted h y =
        (shifted h x + I * x + (shifted h y + I * y)) - I * ((x+y:ℝ):ℂ) by
      rw [ofReal_add];ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
    linarith [norm_add_le (shifted h x + I * x) (shifted h y + I * y)]
  have hz : ‖shifted h z‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [unit,norm_exp_I_mul_ofReal]
    have hm := norm_add_le (1:ℂ) (h:ℂ)
    rw [norm_one,Complex.norm_of_nonneg hh.le] at hm
    linarith
  change ‖second (shifted h x) (shifted h y) (shifted h z)‖ ≤ _
  rw [second,add_assoc,← add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have hp := mul_le_mul (first x ux ha) (first y uy hb) (norm_nonneg _) (by positivity)
  have hq := mul_le_mul hsum hz (norm_nonneg _) (by positivity)
  nlinarith only [hp,hq,Real.sq_sqrt ht.le]

theorem lower (h : ℝ) (ht : 0 < t) (hs : 5 * Real.sqrt t ≤ 1)
    (hx : x ∈ Icc (Real.sqrt t) (2*Real.sqrt t)) (hy : y ∈ Icc (-x) (-x+t))
    (hz : z ∈ Icc 1 (3/2)) :
    t / 1024 ≤ ‖V (shifted h) (x,y,z)‖^2 := by
  have hl := small ht hs
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  obtain ⟨hz₁,hz₂⟩ := hz
  have u (a b c : ℝ) (he : c ≤ |a-b|) (hu : |a-b| ≤ 2) :
      c/2 ≤ ‖shifted h a - shifted h b‖ :=
    (div_le_div_of_nonneg_right he (by norm_num)).trans (chord (hu.trans Real.two_le_pi))
  have h₁ := u x y (Real.sqrt t) ((by linarith : Real.sqrt t ≤ x-y).trans (le_abs_self _))
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := u x z (1/2) ((by linarith : 1/2 ≤ -(x-z)).trans (neg_le_abs _))
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₃ := u y z (1/2) ((by linarith : 1/2 ≤ -(y-z)).trans (neg_le_abs _))
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  simp only [V,gap,norm_mul]
  have h₄ := mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)
  have h₅ := mul_le_mul h₄ h₃ (by norm_num) (by positivity)
  exact le_trans (by nlinarith [Real.sq_sqrt ht.le]) (pow_le_pow_left₀ (by positivity) h₅ 2)

end Cue.SeriesLowerPair
