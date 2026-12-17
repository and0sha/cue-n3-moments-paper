import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.LinearCombination

/-! # The Gauss multiplication formula with three factors

Only the constancy of the multiplier will matter. The real identity
follows from Bohr–Mollerup, with normalization at 1. -/
noncomputable section
namespace Cue.AbsoluteThirds
open Set Real

def C := Gamma (1/3) * Gamma (2/3)

theorem cp : 0 < C :=
  mul_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by norm_num))

def F (x : ℝ) := Gamma (x/3) * Gamma ((x+1)/3) * Gamma ((x+2)/3) * 3^(x-1) / C

theorem pos {x : ℝ} (h : 0 < x) : 0 < F x :=
  div_pos (mul_pos (mul_pos (mul_pos (Gamma_pos_of_pos (by positivity))
    (Gamma_pos_of_pos (by positivity))) (Gamma_pos_of_pos (by positivity)))
    (rpow_pos_of_pos (by norm_num) _)) cp

theorem one : F 1 = 1 := by
  rw [F,show (1+1:ℝ) = 2 by norm_num,show ((1:ℝ)+2)/3 = 1 by norm_num,
    Gamma_one,sub_self,rpow_zero,mul_one,mul_one]
  exact div_self cp.ne'

theorem step {x : ℝ} (h : 0 < x) : F (x+1) = x * F x := by
  rw [F,F,show x+1+1 = x+2 by ring,show (x+1+2)/3 = x/3+1 by ring,
    Gamma_add_one (div_ne_zero h.ne' (by norm_num)),
    show x+1-1 = x-1+1 by ring,rpow_add (by norm_num : (0:ℝ) < 3),rpow_one]
  ring

theorem log_f {x : ℝ} (h : 0 < x) :
    log (F x) = log (Gamma (x/3)) + log (Gamma ((x+1)/3)) + log (Gamma ((x+2)/3)) +
      (x-1)*log 3 - log C := by
  have a := (Gamma_pos_of_pos (by positivity : 0 < x/3)).ne'
  have b := (Gamma_pos_of_pos (by positivity : 0 < (x+1)/3)).ne'
  have c := (Gamma_pos_of_pos (by positivity : 0 < (x+2)/3)).ne'
  have d := (rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (x-1)).ne'
  rw [F,log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d) cp.ne',
    log_mul (mul_ne_zero (mul_ne_zero a b) c) d,log_mul (mul_ne_zero a b) c,
    log_mul a b,log_rpow (by norm_num : (0:ℝ) < 3)]

theorem convex : ConvexOn ℝ (Ioi 0) (log ∘ F) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have h : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  have hs (r : ℝ) (hr : 0 ≤ r) : log (Gamma ((a*x+b*y+r)/3)) ≤
      a*log (Gamma ((x+r)/3))+b*log (Gamma ((y+r)/3)) := by
    have hu := convexOn_log_Gamma.2
      (show (x+r)/3 ∈ Ioi (0:ℝ) from div_pos (add_pos_of_pos_of_nonneg hx hr) (by norm_num))
      (show (y+r)/3 ∈ Ioi (0:ℝ) from div_pos (add_pos_of_pos_of_nonneg hy hr) (by norm_num))
      ha hb hab
    simp only [Function.comp_apply,smul_eq_mul] at hu
    rw [show a*((x+r)/3)+b*((y+r)/3) = (a*x+b*y+r)/3 by
      linear_combination (r/3)*hab] at hu
    exact hu
  simp only [Function.comp_apply,smul_eq_mul,log_f hx,log_f hy,log_f h]
  have h₀ := hs 0 le_rfl
  rw [add_zero,add_zero,add_zero] at h₀
  linear_combination h₀ + hs 1 (by norm_num) + hs 2 (by norm_num) +
    (log 3 + log C)*hab

theorem real {x : ℝ} (h : 0 < x) :
    Gamma (x/3)*Gamma ((x+1)/3)*Gamma ((x+2)/3) = Gamma x * 3^(1-x) * C := by
  have he : F x = Gamma x := eq_Gamma_of_log_convex convex step pos one h
  have hp := (rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (x-1)).ne'
  rw [← he,F,show 1-x = -(x-1) by ring,rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  have hn := cp.ne'
  field_simp

open Filter
open scoped Topology

theorem triplication (s : ℂ) :
    Complex.Gamma (s/3)*Complex.Gamma ((s+1)/3)*Complex.Gamma ((s+2)/3) =
    Complex.Gamma s * (3:ℂ)^(1-s) * (C:ℂ) := by
  let lhs := fun z : ℂ => (Complex.Gamma (z/3))⁻¹ * (Complex.Gamma ((z+1)/3))⁻¹ *
    (Complex.Gamma ((z+2)/3))⁻¹
  let rhs := fun z : ℂ => (Complex.Gamma z)⁻¹ * (3:ℂ)^(z-1) * (C:ℂ)⁻¹
  have hl : AnalyticOnNhd ℂ lhs univ := by
    have hh (f : ℂ → ℂ) (h : Differentiable ℂ f) :=
      Complex.differentiable_one_div_Gamma.comp h
    have hd : Differentiable ℂ lhs :=
      ((hh (fun z => z/3) (by fun_prop)).mul (hh (fun z => (z+1)/3) (by fun_prop))).mul
        (hh (fun z => (z+2)/3) (by fun_prop))
    exact fun z _ => hd.analyticAt z
  have hr : AnalyticOnNhd ℂ rhs univ := by
    have h : Differentiable ℂ (fun z : ℂ => (3:ℂ)^(z-1)) :=
      fun z => DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
    exact fun z _ => ((Complex.differentiable_one_div_Gamma.mul h).mul_const _).analyticAt z
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({(1:ℝ)}ᶜ)))
    · exact eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun _ h => Complex.ofReal_ne_one.mpr h)
  have hx (t : ℝ) (h : 0 < t) : lhs t = rhs t := by
    have he := congrArg Complex.ofReal (real h)
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_cpow (by norm_num),← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal,← Complex.Gamma_ofReal] at he
    push_cast at he
    unfold lhs rhs
    rw [← mul_inv,← mul_inv,he,mul_inv,mul_inv,← Complex.cpow_neg,neg_sub]
  have he : lhs = rhs := hl.eq_of_frequently_eq hr (ht.frequently <|
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).frequently.mono hx)
  have hu := congrArg Inv.inv (congrFun he s)
  simp only [lhs,rhs,mul_inv,inv_inv,← Complex.cpow_neg,neg_sub] at hu
  exact hu

end Cue.AbsoluteThirds
