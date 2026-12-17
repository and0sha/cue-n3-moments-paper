import Cue.AbsoluteRadius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An elementary Feynman parameter identity for two fifth powers -/
noncomputable section
namespace Cue.AbsoluteBlend
open MeasureTheory Set

def P (u : ℝ) := 126*u^5 - 420*u^6 + 540*u^7 - 315*u^8 + 70*u^9

theorem dp (u : ℝ) : HasDerivAt P (630*u^4*(1-u)^4) u := by
  have d := hasDerivAt_id' u
  apply ((((((d.pow 5).const_mul 126).sub ((d.pow 6).const_mul 420)).add
     ((d.pow 7).const_mul 540)).sub ((d.pow 8).const_mul 315)).add
     ((d.pow 9).const_mul 70)).congr_deriv
  simp only [Nat.cast_ofNat]
  ring

def mix (a b t : ℝ) := t*a+(1-t)*b

def g (a b t : ℝ) := 630*t^4*(1-t)^4 / (mix a b t)^10

def G (a b t : ℝ) := P (t*a/mix a b t)/(a*b)^5

variable {a b t : ℝ}

theorem pos (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) : 0 < mix a b t := by
  unfold mix
  rcases ht.1.eq_or_lt with h|h
  · rw [← h];simpa
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

theorem derivative (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (G a b) (g a b t) t := by
  have hm := pos ha hb ht
  have d := hasDerivAt_id' t
  have dm : HasDerivAt (mix a b) (a-b) t := by
    apply ((d.mul_const a).add ((d.const_sub 1).mul_const b)).congr_deriv
    ring
  have h := (d.mul_const a).div dm hm.ne'
  apply (((dp _).comp t h).div_const ((a*b)^5)).congr_deriv
  simp only [g,Pi.div_apply]
  have he : 1-t*a/mix a b t = (1-t)*b/mix a b t := by
    rw [eq_div_iff hm.ne',sub_mul,div_mul_cancel₀ _ hm.ne',one_mul,mix]
    ring
  rw [he]
  field_simp
  unfold mix
  ring

theorem integral (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioo (0:ℝ) 1, g a b t) = 1/(a*b)^5 := by
  have hc : ContinuousOn (g a b) (Icc (0:ℝ) 1) := by
    unfold g
    exact (by fun_prop : Continuous (fun t : ℝ => 630*t^4*(1-t)^4)).continuousOn.div
      ((by unfold mix;fun_prop : Continuous (fun t : ℝ => (mix a b t)^10)).continuousOn)
      (fun _ ht => pow_ne_zero 10 (pos ha hb ht).ne')
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => derivative ha hb (by rwa [uIcc_of_le zero_le_one] at ht))
      (hc.intervalIntegrable_of_Icc zero_le_one)]
  norm_num [G,mix,P,div_self ha.ne']

end Cue.AbsoluteBlend
