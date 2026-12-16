import Cue.FirstCenter
import Cue.FirstLimit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The exterior mode with exponent 4k+9 from the physical Weyl integral

In a left half-plane this is the leading asymptotic. The normalization
below uses t = s-1, as in the connection formula. -/
noncomputable section
namespace Cue.FirstAsymptotic
open ZeroLocus hiding D
open FirstBound FirstLimit FirstCenter MeasureTheory Set Filter Complex
open scoped Topology Real
attribute [local instance] FirstLimit.haar

theorem homogeneous (k : ℂ) {h : ℝ} (hh : 0 < h) (p : Angles) :
    power k (shifted h) (h • p) =
      (h:ℂ)^(4*k) * (h:ℂ)^6 * power k (scaled h) p := by
  have hs (x : ℝ) : shifted h (h*x) = (h:ℂ)*scaled h x := by
    rw [scaled,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hh.ne')]
    rfl
  have hd : D (shifted h) (h • p) = (h:ℂ)^2 * D (scaled h) p := by
    simp only [D,second,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hs]; ring
  have hv : V (shifted h) (h • p) = (h:ℂ)^3 * V (scaled h) p := by
    simp only [V,gap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hs]; ring
  have he : ((h^4:ℝ):ℂ)^k = (h:ℂ)^(4*k) := by
    simpa using (Complex.cpow_mul_ofReal_nonneg hh.le (4:ℝ) k).symm
  rw [power,hd,hv,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg hh.le,
    mul_pow,mul_pow,← pow_mul,← pow_mul,ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (sq_nonneg _),show 2*2 = (4:ℕ) by decide,he]
  simp only [power,ofReal_mul,ofReal_pow]
  ring

theorem dilation (k : ℂ) {h : ℝ} (hh : 0 < h) :
    Physical.original k ((1+h)^2) =
      (h:ℂ)^(4*k+9) * (C * ∫ p, blown k h p) := by
  let F := centered.indicator (power k (shifted h))
  have hi := Measure.integral_comp_smul_of_nonneg volume F h (hR := hh.le)
  have he : (fun p : Angles => F (h • p)) =
      fun p => ((h:ℂ)^(4*k) * (h:ℂ)^6) * blown k h p := by
    funext p
    by_cases hp : h • p ∈ centered
    · rw [blown,indicator_of_mem (show p ∈ (fun p => h • p) ⁻¹' centered from hp)]
      exact (indicator_of_mem hp _).trans (homogeneous k hh p)
    · simp only [blown,F,indicator_of_notMem hp,indicator_of_notMem
        (show p ∉ (fun p => h • p) ⁻¹' centered from hp),mul_zero]
  rw [he,integral_const_mul,dim,real_smul,ofReal_inv,ofReal_pow,
    ← div_eq_inv_mul,eq_div_iff (pow_ne_zero 3 (ofReal_ne_zero.mpr hh.ne'))] at hi
  rw [equality k h hh,← integral_indicator (show MeasurableSet centered from measurableSet_Icc),
    ← hi,Complex.cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
    show (9:ℂ) = ((9:ℕ):ℂ) from rfl,cpow_natCast]
  ring

def amplitude (k : ℂ) :=
  ((2:ℂ)^(-(4*k+9))) * (C * ∫ p, power k frozen p)

theorem positive {b : ℝ} (hb : b < -9/2) : 0 < (amplitude b).re := by
  have h : ((2:ℂ)^(-(4*(b:ℂ)+9))) = ((2:ℝ)^(-(4*b+9)):ℝ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  have hc : C = ((6*(2*π)^3:ℝ)⁻¹:ℝ) := by unfold C; push_cast; rfl
  have hi := FirstLimit.positive hb
  rw [amplitude,h,hc]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  positivity

theorem limit {k : ℂ} (hk : k.re < -9/2) :
    Tendsto (fun t : ℝ => (t:ℂ)^(-(4*k+9)) * Physical.original k (1+t))
      (𝓝[>] 0) (𝓝 (amplitude k)) := by
  let h (t : ℝ) := Real.sqrt (1+t) - 1
  have hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [h] using (show Continuous h by unfold h; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      change 0 < Real.sqrt (1+t) - 1
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1+t),Real.sqrt_nonneg (1+t)]
  have hf : Tendsto (fun t : ℝ => ((2+h t:ℝ):ℂ)^(-(4*k+9))) (𝓝[>] 0) (𝓝 ((2:ℂ)^(-(4*k+9)))) := by
    have ha : Tendsto (fun t => 2+h t) (𝓝[>] 0) (𝓝 (2:ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ))).add
        (hh.mono_right nhdsWithin_le_nhds)
    simpa only [ofReal_ofNat] using
      (Complex.continuousAt_ofReal_cpow_const 2 (-(4*k+9)) (.inr (by norm_num))).tendsto.comp ha
  refine (hf.mul (tendsto_const_nhds.mul ((FirstLimit.tendsto hk).comp hh))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,hh.eventually self_mem_nhdsWithin] with t ht hh'
  have hp : 0 < h t := hh'
  have ht' : 0 < t := ht
  have he : 1+t = (1+h t)^2 := by
    unfold h
    rw [add_sub_cancel,Real.sq_sqrt (by linarith)]
  have he' : (t:ℂ) = (h t:ℂ)*((2+h t:ℝ):ℂ) := by
    rw [← ofReal_mul]
    exact congrArg ofReal (by nlinarith)
  change _ * (C * ∫ p, blown k (h t) p) = _
  rw [he,dilation k hp,he',Complex.mul_cpow_ofReal_nonneg hp.le (by positivity)]
  simp only [cpow_neg]
  have hn : (h t:ℂ)^(4*k+9) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hp.ne'))
  field_simp

end Cue.FirstAsymptotic
