import Cue.AbsoluteFix

/-! # Conversion of the beta quotient in (4.3) -/
noncomputable section
namespace Cue.AbsoluteRatio
open Complex Cone AbsoluteGamma
variable {k : ℂ}

theorem duplication (hk : Nonresonant k) :
    Gamma (2*k+5)^2 / Gamma (4*k+10) =
    (2:ℂ)^(-2*k-5) * (Gamma (k+5/2)*Gamma (k+3)) / Gamma (2*k+11/2) := by
  have hn : Gamma (2*k+5) ≠ 0 := by
    apply Gamma_ne_zero
    intro n e
    apply hk.1 (-2*(n:ℤ)-10)
    push_cast
    linear_combination 2*e
  have ha := double (2*k+5)
  rw [show 2*(2*k+5) = 4*k+10 by ring,show 2*k+5+1/2 = 2*k+11/2 by ring] at ha
  have hb := double (k+5/2)
  rw [show 2*(k+5/2) = 2*k+5 by ring,show k+5/2+1/2 = k+3 by ring] at hb
  have hs := sn
  have hp : (2:ℂ)^(-2*k-5) = (2:ℂ)^(1-(4*k+10))/(2:ℂ)^(1-(2*k+5)) := by
    rw [← cpow_sub _ _ (by norm_num)]
    congr 1
    ring
  rw [ha,div_div_eq_mul_div,sq,mul_assoc, mul_div_mul_left _ _ hn,hb,hp]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem power (k : ℂ) :
    (9:ℂ)^k*(2:ℂ)^(-2*k-5) = (9/4:ℂ)^k/32 := by
  have he : (9/4:ℂ)^k*(4:ℂ)^k = (9:ℂ)^k := by
    have e := AbsoluteGamma.pow_mul (a := 9/4) (b := 4) (by norm_num) (by norm_num) k
    norm_num at e
    exact e
  have h : (4:ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [show -2*k-5 = -(2*k)-5 by ring,cpow_sub _ _ (by norm_num),
    cpow_neg,two,cpow_ofNat,← he]
  field_simp
  ring

end Cue.AbsoluteRatio
