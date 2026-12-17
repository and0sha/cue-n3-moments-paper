import Cue.AbsoluteRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.Integral

/-! # The remaining Cauchy integral after radial integration -/
noncomputable section
namespace Cue.AbsoluteLine
open Real Filter MeasureTheory Set
open scoped Topology

def f (x : ℝ) := 1/(1+x^2)^6

def g (x : ℝ) :=
  (63/256)*arctan x + 63/256*(x/(1+x^2)) +
  21/128*(x/(1+x^2)^2) + 21/160*(x/(1+x^2)^3) +
  9/80*(x/(1+x^2)^4) + 1/10*(x/(1+x^2)^5)

theorem derivative (x : ℝ) : HasDerivAt g (f x) x := by
  have hp : 0 < 1+x^2 := by positivity
  have h := hasDerivAt_id' x
  have a := (h.pow 2).const_add 1
  have b (n : ℕ) := h.div (a.pow n) (pow_ne_zero n hp.ne')
  have d := ((((((hasDerivAt_arctan x).const_mul (63/256)).add
    ((h.div a hp.ne').const_mul (63/256))).add ((b 2).const_mul (21/128))).add
    ((b 3).const_mul (21/160))).add ((b 4).const_mul (9/80))).add ((b 5).const_mul (1/10))
  apply d.congr_deriv
  norm_num [f,Pi.pow_apply]
  field_simp
  ring

theorem top : Tendsto g atTop (𝓝 (63/256*(π/2))) := by
  have ha : Tendsto (fun x : ℝ => x/(1+x^2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x+x⁻¹) atTop atTop :=
      tendsto_id.atTop_add tendsto_inv_atTop_zero
    refine (tendsto_inv_atTop_zero.comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change (x+x⁻¹)⁻¹ = x/(1+x^2)
    have he : x+x⁻¹ = (1+x^2)/x := by field_simp;ring
    rw [he,inv_div]
  have hb : Tendsto (fun x : ℝ => (1+x^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hh (n : ℕ) : Tendsto (fun x : ℝ => x/(1+x^2)^(n+1)) atTop (𝓝 0) := by
    have he := ha.mul (hb.pow n)
    rw [zero_mul] at he
    refine he.congr fun x => ?_
    simp only [pow_succ' (1+x^2) n,div_eq_mul_inv,inv_pow,mul_inv,mul_assoc]
  have hc := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  simpa only [g,mul_zero,add_zero] using (((((hc.const_mul (63/256)).add
    (ha.const_mul (63/256))).add ((hh 1).const_mul (21/128))).add
    ((hh 2).const_mul (21/160))).add ((hh 3).const_mul (9/80))).add ((hh 4).const_mul (1/10))

theorem integral : (∫ x, f x) = 63*π/256 := by
  have h : (∫ x in Ioi (0:ℝ), f x) = 63/256*(π/2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => derivative x)
      (fun x _ => by unfold f;positivity) top]
    simp [g]
  have h' : (∫ x in Iic (0:ℝ), f x) = 63/256*(π/2) := by
    rw [← integral_indicator measurableSet_Iic,← integral_neg_eq_self,
      ← h,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
    congr 1
    ext x
    simp [Set.indicator,f]
  have hn : 63/256*(π/2) ≠ 0 := by positivity
  rw [← intervalIntegral.integral_Iic_add_Ioi
    (Integrable.of_integral_ne_zero (h' ▸ hn)) (Integrable.of_integral_ne_zero (h ▸ hn)),h',h]
  ring

end Cue.AbsoluteLine
