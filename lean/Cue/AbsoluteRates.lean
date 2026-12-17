import Cue.AbsoluteQuarter

/-! # Logarithmic derivatives of reciprocal gamma at the two collisions

The values at positive integers and half-integers are obtained by
the shift and duplication formulas. The derivative at one cancels. -/
noncomputable section
namespace Cue.AbsoluteRates
open Complex AbsoluteGamma AbsoluteForm AbsoluteSpecial
open scoped Real

def Rate (F : ℂ → ℂ) (c r : ℂ) := HasDerivAt F (F c * r) c

variable {F G : ℂ → ℂ} {c r s : ℂ}

theorem Rate.mul (hf : Rate F c r) (hg : Rate G c s) :
    Rate (fun x => F x * G x) c (r+s) := by
  unfold Rate at *
  convert hf.mul hg using 1
  ring

theorem Rate.div (hf : Rate F c r) (hg : Rate G c s) (h : G c ≠ 0) :
    Rate (fun x => F x / G x) c (r-s) := by
  unfold Rate at *
  convert hf.div hg h using 1
  field_simp

theorem Rate.neg (hf : Rate F c r) : Rate (fun x => -F x) c r := by
  unfold Rate at *
  simpa only [neg_mul] using hf.neg

theorem Rate.sq (hf : Rate F c r) : Rate (fun x => F x ^ 2) c (r+r) := by
  simpa only [pow_two] using hf.mul hf

theorem Rate.unique (hf : Rate F c r) (hg : Rate F c s) (h : F c ≠ 0) : r = s :=
  mul_left_cancel₀ h (HasDerivAt.unique hf hg)

theorem fixed (c d : ℂ) : Rate (fun _ => d) c 0 := by
  simpa only [Rate,mul_zero] using hasDerivAt_const c d

theorem power (c : ℂ) (h : HasDerivAt F r c) {a : ℂ} (ha : a ≠ 0) :
    Rate (fun z => a^(F z)) c (log a * r) := by
  unfold Rate
  simp_rw [cpow_def_of_ne_zero ha]
  exact (h.const_mul (log a)).cexp

theorem simple (c : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Rate (fun z : ℂ => a^z) c (log a) := by
  simpa only [mul_one] using power c (hasDerivAt_id' c) ha

def D (z : ℂ) := deriv g z / g z

theorem dg (h : HasDerivAt F r c) (hp : 0 < (F c).re) :
    Rate (fun x => g (F x)) c (r * D (F c)) := by
  unfold Rate D
  convert (entire (F c)).hasDerivAt.comp c h using 1
  have hn := g_pos hp
  field_simp

theorem shift (z : ℂ) (hz : 0 < z.re) :
    D (z+1) = D z - 1/z := by
  have h : Rate g z (1/z + 1 * D (z+1)) := by
    have hn : z ≠ 0 := by intro e;rw [e,zero_re] at hz;exact lt_irrefl _ hz
    have ha : Rate (fun x => x) z (1/z) := by
      unfold Rate
      rw [mul_one_div,div_self hn]
      exact hasDerivAt_id' _
    have hb := dg ((hasDerivAt_id' z).add_const (1:ℂ)) (by norm_num;linarith)
    have he : g = fun x => x*g (x+1) := funext AbsoluteForm.next
    exact he.symm ▸ ha.mul hb
  have hd : Rate g z (1 * D z) := dg (hasDerivAt_id' z) hz
  have hu := h.unique hd (g_pos hz)
  linear_combination hu

theorem half : D (1/2) = D 1 + 2*log 2 := by
  let F (z : ℂ) := g z * g (z+1/2)
  have he : F = fun z => ((2:ℂ)^(2*z-1)*g (2*z)) / S := by
    funext z
    rw [show F z = g z * g (z+1/2) from rfl,g,g,g,← mul_inv,
      Gamma_mul_Gamma_add_half,show 1-2*z = -(2*z-1) by ring,cpow_neg]
    simp only [mul_inv,inv_inv,div_eq_mul_inv,S]
    ring
  have h₁ : Rate F (1/2) (D (1/2)+D 1) := by
    have h := (dg (hasDerivAt_id' (1/2:ℂ)) (by norm_num)).mul
      (dg ((hasDerivAt_id' (1/2:ℂ)).add_const (1/2)) (by norm_num))
    simpa only [one_mul,add_halves] using h
  have h₂ : Rate F (1/2) (log 2 * 2 + 2 * D 1) := by
    rw [he]
    have h := (hasDerivAt_id' (1/2:ℂ)).const_mul (2:ℂ)
    have hD := ((power _ (h.sub_const 1) (by norm_num : (2:ℂ) ≠ 0)).mul
      (dg h (by norm_num))).div (fixed _ S) sn
    simpa only [mul_one,show (2:ℂ)*(1/2) = 1 by norm_num,sub_zero] using hD
  have hx : F (1/2) ≠ 0 := mul_ne_zero (g_pos (by norm_num)) (g_pos (by norm_num))
  linear_combination h₁.unique h₂ hx

theorem d3 : D 3 = D 1 - 3/2 := by
  rw [show (3:ℂ) = 1+1+1 by norm_num,shift _ (by norm_num),shift _ (by norm_num)]
  ring

theorem d7 : D 7 = D 1 - 49/20 := by
  rw [show (7:ℂ) = 3+1+1+1+1 by norm_num,shift _ (by norm_num),shift _ (by norm_num),
    shift _ (by norm_num),shift _ (by norm_num),d3]
  ring

theorem d32 : D (3/2) = D (1/2) - 2 := by
  rw [show (3/2:ℂ) = 1/2+1 by norm_num,shift _ (by norm_num)]
  ring

theorem d52 : D (5/2) = D (1/2) - 8/3 := by
  rw [show (5/2:ℂ) = 3/2+1 by norm_num,shift _ (by norm_num),d32]
  ring

theorem d72 : D (7/2) = D (1/2) - 46/15 := by
  rw [show (7/2:ℂ) = 5/2+1 by norm_num,shift _ (by norm_num),d52]
  ring

theorem log8 : log 18 - log (9/4) = ((Real.log 8:ℝ):ℂ) := by
  rw [show (8:ℝ) = 18/(9/4) by norm_num,Real.log_div (by norm_num) (by norm_num),ofReal_sub,
    ofReal_log (by norm_num),ofReal_log (by norm_num)]
  norm_num

theorem log128 : log 16 - log 18 + 4*log 2 = ((Real.log (128/9):ℝ):ℂ) := by
  rw [show (128/9:ℝ) = 16/18*2^4 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
    Real.log_pow,ofReal_add,ofReal_sub,ofReal_mul,ofReal_log (by norm_num),
    ofReal_log (by norm_num),ofReal_log (by norm_num)]
  norm_num

end Cue.AbsoluteRates
