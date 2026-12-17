import Cue.UnitConnection

/-! # Gamma and power identities for the absolute coefficients -/
noncomputable section
namespace Cue.AbsoluteGamma
open Complex Cone
open scoped Real

variable {k : ℂ}

def S : ℂ := (Real.sqrt π : ℝ)
def U : ℂ := (Real.sqrt 3 : ℝ)
def V : ℂ := (Real.sqrt 2 : ℝ)

theorem pn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
theorem sn : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
theorem un : U ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
theorem vn : V ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem sqS : S^2 = π := by rw [S,← ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
theorem sqU : U^2 = 3 := by rw [U,← ofReal_pow,Real.sq_sqrt (by norm_num),ofReal_ofNat]
theorem sqV : V^2 = 2 := by rw [V,← ofReal_pow,Real.sq_sqrt (by norm_num),ofReal_ofNat]

theorem half : Gamma (1/2) = S := by
  simpa only [S,ofReal_div,ofReal_one,ofReal_ofNat,← Gamma_ofReal] using
    congrArg ofReal Real.Gamma_one_half_eq

theorem three : Gamma (3/2) = S/2 := by
  rw [show (3/2:ℂ) = 1/2+1 by norm_num,Gamma_add_one _ (by norm_num),half]
  ring

theorem sqrtTwo : (2:ℂ)^((1:ℂ)/2) = V := by
  rw [V,Real.sqrt_eq_rpow,ofReal_cpow (by norm_num)]
  push_cast
  rfl

theorem positive (n : ℕ) (h : 0 < n) (z : ℂ) : (n:ℂ)^z ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr h.ne'))

theorem pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    (a:ℂ)^z * (b:ℂ)^z = ((a*b:ℝ):ℂ)^z := by
  rw [ofReal_mul,mul_cpow_ofReal_nonneg ha hb]

theorem two (z : ℂ) : (2:ℂ)^(2*z) = (4:ℂ)^z := by
  convert natCast_cpow_natCast_mul 2 2 z using 1
  norm_num

theorem four (z : ℂ) : (2:ℂ)^(4*z) = (16:ℂ)^z := by
  convert natCast_cpow_natCast_mul 2 4 z using 1
  norm_num

theorem six (z : ℂ) : (6:ℂ)^(2*z) = (36:ℂ)^z := by
  convert natCast_cpow_natCast_mul 6 2 z using 1
  norm_num

theorem sin_cos (h : Nonresonant k) : sin (π*k) ≠ 0 ∧ cos (π*k) ≠ 0 := by
  have he := Mellin.sine_p_ne h
  rw [Mellin.sine_p,sin_two_mul] at he
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp he).1).2,(mul_ne_zero_iff.mp he).2⟩

theorem sin3 (h : Nonresonant k) : sin (3*(π*k)) ≠ 0 := by
  intro e
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp e
  exact h.2 n (mul_right_cancel₀ pn (by linear_combination hn))

theorem cos2 (h : Nonresonant k) : cos (2*(π*k)) ≠ 0 := by
  intro e
  apply Mellin.tangent_ne h
  rw [tan_eq_sin_div_cos,mul_assoc,e,div_zero]

theorem reflection {s : ℂ} (h : sin (π*s) ≠ 0) :
    Gamma s ≠ 0 ∧ Gamma (1-s) ≠ 0 := by
  rw [← mul_ne_zero_iff,Gamma_mul_Gamma_one_sub]
  exact div_ne_zero pn h

theorem reflect (s : ℂ) (h : sin (π*s) ≠ 0) :
    Gamma s = π / (sin (π*s)*Gamma (1-s)) := by
  rw [← div_div,eq_div_iff (reflection h).2,Gamma_mul_Gamma_one_sub]

theorem inv_reflect (s : ℂ) (h : sin (π*s) ≠ 0) :
    (Gamma s)⁻¹ = sin (π*s) / π * Gamma (1-s) := by
  rw [reflect s h,inv_div,mul_div_right_comm]

theorem double (z : ℂ) : Gamma (2*z) =
    Gamma z * Gamma (z+1/2) / ((2:ℂ)^(1-2*z)*S) := by
  rw [Gamma_mul_Gamma_add_half,eq_div_iff
    (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))) sn),mul_assoc]
  rfl

end Cue.AbsoluteGamma
