import Cue.AbsolutePositive
import Cue.AbsoluteMultiply

/-! # Constant normalized values of the three gamma models -/
noncomputable section
namespace Cue.AbsoluteScale
open Complex Cone EdgeFactors ResidueParameter AbsoluteGamma AbsoluteForm AbsolutePositive
open AbsoluteMultiply NoZeroTrig VerticalGamma
open scoped Real

variable {k : ℂ}

def U₀ : Face → ℂ
  | .triple => (2:ℂ)^(1-11/2:ℂ)*S
  | .radial => (AbsoluteThirds.C:ℂ)/3^5
  | .pair => (2:ℂ)^(1-7/2:ℂ)*S

theorem scale_rate (f : Face) (hk : -1 < k.re) :
    scale f k * (base f)^k * quotient f k = U₀ f := by
  have hg : Gamma (k+1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp;linarith)
  cases f with
  | triple =>
    have he : (16/9:ℂ)^k * (9/4:ℂ)^k = (4:ℂ)^k := by
      have hx := AbsoluteGamma.pow_mul (by norm_num : (0:ℝ) ≤ 16/9) (by norm_num : (0:ℝ) ≤ 9/4) k
      rw [show (16/9:ℝ)*(9/4) = 4 by norm_num] at hx
      push_cast at hx
      exact hx
    have hn0 : Gamma (k+5) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hn1 : Gamma (k+9/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hu := double_rate k (11/4) (by norm_num;linarith)
    rw [show (11/4:ℂ)+1/2 = 13/4 by norm_num,
      show (2:ℂ)*(11/4) = 11/2 by norm_num] at hu
    simp only [scale,base,quotient,U₀,VerticalScale.family,VerticalBeta.Q,
      ofReal_div,ofReal_ofNat,ofReal_zero]
    rw [show k+4+1 = k+5 by ring,
      show k+7/4+1 = k+11/4 by ring,
      show k+9/4+1 = k+13/4 by ring,
      show k+7/2+1 = k+9/2 by ring,add_zero,
      ← hu,← he]
    field_simp (disch := first | assumption | positivity | apply Gamma_ne_zero_of_re_pos; norm_num; linarith)
  | radial =>
    have he : (3/2:ℂ)^k * (18:ℂ)^k = (27:ℂ)^k := by
      have hx := AbsoluteGamma.pow_mul (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (0:ℝ) ≤ 18) k
      rw [show (3/2:ℝ)*(18) = 27 by norm_num] at hx
      push_cast at hx
      exact hx
    have hn0 : Gamma (k+2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hn1 : Gamma (k+4) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hn2 : Gamma (k+7/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hu := third_rate hk
    simp only [scale,base,quotient,U₀,VerticalScale.family,VerticalBeta.Q,
      ofReal_div,ofReal_ofNat,ofReal_zero]
    rw [show k+5/2+1 = k+7/2 by ring,
      show k+4/3+1 = k+7/3 by ring,
      show k+5/3+1 = k+8/3 by ring,
      show k+3+1 = k+4 by ring,add_zero,
      ← hu,← he]
    field_simp (disch := first | assumption | positivity | apply Gamma_ne_zero_of_re_pos; norm_num; linarith)
  | pair =>
    have he : (1/4:ℂ)^k * (16:ℂ)^k = (4:ℂ)^k := by
      have hx := AbsoluteGamma.pow_mul (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 16) k
      rw [show (1/4:ℝ)*(16) = 4 by norm_num] at hx
      push_cast at hx
      exact hx
    have hn0 : Gamma (k+3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hn1 : Gamma (k+5/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num;linarith)
    have hu := double_rate k (7/4) (by norm_num;linarith)
    rw [show (7/4:ℂ)+1/2 = 9/4 by norm_num,
      show (2:ℂ)*(7/4) = 7/2 by norm_num] at hu
    simp only [scale,base,quotient,U₀,VerticalScale.family,VerticalBeta.Q,
      ofReal_div,ofReal_ofNat,ofReal_zero,ofReal_one]
    rw [show k+2+1 = k+3 by ring,
      show k+3/4+1 = k+7/4 by ring,
      show k+5/4+1 = k+9/4 by ring,
      show k+3/2+1 = k+5/2 by ring,add_zero,
      ← hu,← he]
    field_simp (disch := first | assumption | positivity | apply Gamma_ne_zero_of_re_pos; norm_num; linarith)

def constant (f : Face) := coefficient f * U₀ f

theorem normalized (f : Face) (hk : k ∈ domain) :
    scale f k * (T f k * B f k) = constant f := by
  rw [formula f hk.2,mul_div_cancel₀ _ (NoZeroTrig.analytic f hk).2,constant,
    ← scale_rate f hk.1]
  ring
theorem cn (f : Face) : constant f ≠ 0 := by
  have hK : K ≠ 0 := by
    unfold K
    have ht : (((2/3:ℝ)^(3/2:ℝ) : ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hp := pn
    exact div_ne_zero (mul_ne_zero (by norm_num) ht)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hp)))
  have hC : (AbsoluteThirds.C:ℂ) ≠ 0 := ofReal_ne_zero.mpr AbsoluteThirds.cp.ne'
  have hp := pn
  have hs := sn
  have hu := un
  cases f <;> simp only [constant,coefficient,U₀,c₄,c₃,c₂] <;>
    simp [hK,hC,hp,hu,hs]

theorem B_ne (f : Face) (hk : k ∈ domain) : B f k ≠ 0 := by
  intro h
  exact cn f (by rw [← normalized f hk,h,mul_zero,mul_zero])

theorem Q_ne (f : Face) (hk : k ∈ domain) : Q f k ≠ 0 := by
  intro h
  exact B_ne f hk (by rw [B,h,div_zero])

end Cue.AbsoluteScale
