import Cue.FirstBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Centering the actual angular integral and separating the scale -/
noncomputable section
namespace Cue.FirstCenter
open ZeroLocus hiding D
open FirstBound Physical Torus MeasureTheory Set
open scoped Real

private theorem center_one (F : ℝ → ℂ) (hp : Function.Periodic F (2*π)) :
    (∫ x in Icc 0 (2*π), F x) = ∫ x in Icc (-π) π, F x := by
  have h := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π + 2*π = π by ring,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h
  simpa only [integral_Icc_eq_integral_Ioc] using h

theorem iterated (F : Angles → ℂ) (h : Continuous F) (u v : ℝ) :
    (∫ p in Icc (u,u,u) (v,v,v), F p) =
    ∫ x in Icc u v, ∫ y in Icc u v, ∫ z in Icc u v, F (x,y,z) := by
  have hbox : Icc (u,u,u) (v,v,v) = Icc u v ×ˢ (Icc u v ×ˢ Icc u v) := by
    ext p
    change ((u ≤ p.1 ∧ u ≤ p.2.1 ∧ u ≤ p.2.2) ∧ p.1 ≤ v ∧ p.2.1 ≤ v ∧ p.2.2 ≤ v) ↔
      (u ≤ p.1 ∧ p.1 ≤ v) ∧ (u ≤ p.2.1 ∧ p.2.1 ≤ v) ∧ u ≤ p.2.2 ∧ p.2.2 ≤ v
    tauto
  have H := isCompact_Icc (a := u) (b := v)
  rw [hbox,Measure.volume_eq_prod ℝ (ℝ × ℝ),setIntegral_prod _
    (h.continuousOn.integrableOn_compact (H.prod (H.prod H)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact setIntegral_prod _
    ((h.comp (continuous_const (y := x) |>.prodMk continuous_id)).continuousOn.integrableOn_compact
      (H.prod H))

theorem center (F : Angles → ℂ) (h : Continuous F)
    (h₁ : ∀ x y z, F (x+2*π,y,z) = F (x,y,z))
    (h₂ : ∀ x y z, F (x,y+2*π,z) = F (x,y,z))
    (h₃ : ∀ x y z, F (x,y,z+2*π) = F (x,y,z)) :
    (∫ p in cube, F p) = ∫ p in centered, F p := by
  rw [show cube = Icc ((0,0,0):Angles) (2*π,2*π,2*π) from rfl,centered,
    iterated F h,iterated F h,center_one _ (by intro a; simp only [h₁])]
  apply integral_congr_ae
  filter_upwards with x
  rw [center_one _ (by intro a; simp only [h₂])]
  apply integral_congr_ae
  filter_upwards with y
  exact center_one _ (h₃ x y)

def shifted (h θ : ℝ) := (1:ℂ) + h - unit θ

theorem unit_eq (θ : ℝ) : unit θ = x 0 θ := by simp [unit,x,mul_comm Complex.I]

theorem physical (k : ℂ) (h : ℝ) (hh : 0 < h) (p : Angles) :
    ((‖deriv (Λ p) (Real.sqrt ((1+h)^2) : ℂ)‖ ^ 2 : ℝ) : ℂ)^k *
      ((‖Δ (0,p)‖^2 : ℝ) : ℂ) = power k (shifted h) p := by
  have hd : deriv (cubic p) ((1+h:ℝ):ℂ) = D (shifted h) p := by
    rw [(cubic_deriv _ _).deriv]
    simp only [D,second,e₁,e₂,shifted,unit_eq,x₁,x₂,x₃,Complex.ofReal_add,Complex.ofReal_one]
    ring
  have hv : Δ (0,p) = -V (shifted h) p := by
    simp only [V,gap,Δ,shifted,unit_eq,x₁,x₂,x₃]; ring
  rw [Real.sqrt_sq (by positivity),deriv_norm,hd,hv,norm_neg]
  rfl

def C : ℂ := (6 * (2 * (Real.pi:ℂ))^3)⁻¹

theorem equality (k : ℂ) (h : ℝ) (hh : 0 < h) :
    original k ((1+h)^2) = C * ∫ p in centered, power k (shifted h) p := by
  have he (x : ℝ) : shifted h x = (h:ℂ) * scaled h (x/h) := by
    rw [scaled,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
    rfl
  have hc : Continuous (power k (shifted h)) := by
    have hh' : Continuous (shifted h) := by unfold shifted unit; fun_prop
    have hd : Continuous (D (shifted h)) := by unfold D second; fun_prop
    have hv : Continuous (V (shifted h)) := by unfold V gap; fun_prop
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (hv.norm.pow _))
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : D (shifted h) p ≠ 0 := by
      have hm : D (shifted h) p = (h:ℂ)^2 *
          D (scaled h) (p.1/h,p.2.1/h,p.2.2/h) := by
        simp only [D,second,he]; ring
      rw [hm]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))
        (norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (distances (real_scaled hh) _).1)))
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)))).comp (f := fun a => ‖D (shifted h) a‖^2)
        (hd.norm.pow _).continuousAt
  unfold original
  simp_rw [physical k h hh]
  refine congrArg (C * ·) (center _ hc ?_ ?_ ?_)
  all_goals
    intro x y z
    simp only [power,D,V,shifted,unit_eq,x_periodic]

end Cue.FirstCenter
