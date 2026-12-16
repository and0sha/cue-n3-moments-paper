import Cue.VerticalGrowth
import Cue.VerticalLiouville

/-! # Vertical bounds for the pair discrepancy -/
noncomputable section
namespace Cue.LimitGrowth
open Complex Filter EdgeResidue EdgeFactors
open scoped Real

def PolyBound (F : ℂ → ℂ) :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
    ‖F z‖ ≤ C*(1+|z.im|)^N

variable {F G : ℂ → ℂ}

theorem PolyBound.mul (hf : PolyBound F) (hg : PolyBound G) :
    PolyBound (fun z => F z * G z) := by
  obtain ⟨C,n,hC,h⟩ := hf
  obtain ⟨D,m,hD,g⟩ := hg
  refine ⟨C*D,n+m,by positivity,fun z hl hu hi => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (h z hl hu hi) (g z hl hu hi) (norm_nonneg _) (by positivity)

theorem PolyBound.sub (hf : PolyBound F) (hg : PolyBound G) :
    PolyBound (fun z => F z - G z) := by
  obtain ⟨C,n,hC,h⟩ := hf
  obtain ⟨D,m,hD,g⟩ := hg
  refine ⟨C+D,n+m,by positivity,fun z hl hu hi => ?_⟩
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((h z hl hu hi).trans ?_) ((g z hl hu hi).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hD

theorem cot_positive {w : ℂ} (hw : 2 ≤ w.im) : ‖cot w‖ ≤ 2 := by
  have h₁ : ‖exp (w*I)‖ ≤ 1 := by
    rw [norm_exp,mul_I_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : 3 ≤ ‖exp (-w*I)‖ := by
    rw [norm_exp,mul_I_re,neg_im,neg_neg]
    linarith [Real.add_one_le_exp w.im]
  have h₃ := norm_sub_norm_le (exp (-w*I)) (exp (w*I))
  rw [cot_eq_cos_div_sin,norm_div,sin,cos,norm_div,norm_div,norm_mul,norm_I,Complex.norm_two,mul_one,
    div_le_iff₀ (by linarith)]
  linarith [norm_add_le (exp (w*I)) (exp (-w*I))]

theorem cot_bound {z : ℂ} (hi : 1 ≤ |z.im|) : ‖cot (π*z)‖ ≤ 2 := by
  have hh : 2 ≤ π := by linarith [Real.one_le_pi_div_two]
  have he : 2 ≤ |((π:ℂ)*z).im| := by
    rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos Real.pi_pos]
    exact hh.trans (le_mul_of_one_le_right Real.pi_pos.le hi)
  rcases le_abs.mp he with h|h
  · exact cot_positive h
  · have ht := cot_positive (w := -(π*z)) (by rw [neg_im];linarith)
    simpa [cot_eq_cos_div_sin] using ht

theorem bound (i : Bool) (f : Face) : PolyBound (amplitude i f) :=
  VerticalGrowth.amplitude i f (by norm_num)

theorem cotangent : PolyBound (fun z => -cot (π*z)) := by
  refine ⟨2,0,by norm_num,fun z _ _ hi => ?_⟩
  simpa using cot_bound hi

end Cue.LimitGrowth
