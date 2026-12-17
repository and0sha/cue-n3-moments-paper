import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The elementary radius integral at the anchoring parameter

The substitution u = b / (b+c y²) turns the radial density into a
polynomial. Positivity and the finite limit give absolute convergence. -/
noncomputable section
namespace Cue.AbsoluteRadius
open MeasureTheory Set Filter
open scoped Topology

def primitive (u : ℝ) := -(u^6/12) + 3*u^7/14 - 3*u^8/16 + u^9/18

theorem deriv (u : ℝ) : HasDerivAt primitive (-(u^5 * (1-u)^3)/2) u := by
  have h := hasDerivAt_id' u
  have d := (((((h.pow 6).div_const 12).neg).add
    (((h.pow 7).const_mul 3).div_const 14)).sub
    (((h.pow 8).const_mul 3).div_const 16)).add ((h.pow 9).div_const 18)
  apply d.congr_deriv
  dsimp
  ring

def step (b c y : ℝ) := primitive (b/(b+c*y^2))/(c^4*b^6)

theorem formula {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (y : ℝ) :
    HasDerivAt (step b c) (y^7/(b+c*y^2)^10) y := by
  have h : 0 < b+c*y^2 := by positivity
  have hr := ((hasDerivAt_const y b).div ((((hasDerivAt_id' y).pow 2).const_mul c).const_add b)
    h.ne')
  apply (((deriv _).comp y hr).div_const (c^4*b^6)).congr_deriv
  dsimp
  field_simp
  ring

theorem integral {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫ y in Ioi (0:ℝ), y^7/(b+c*y^2)^10) = 1/(1008*c^4*b^6) := by
  have ht : Tendsto (fun y : ℝ => b+c*y^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hc)
  have hs : Tendsto (step b c) atTop (𝓝 0) := by
    have hz := (show Continuous primitive by unfold primitive;fun_prop).continuousAt
      (x := 0) |>.tendsto.comp (tendsto_const_nhds (x := b) |>.div_atTop ht)
    simpa [step,Function.comp_def,primitive] using hz.div_const (c^4*b^6)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => formula hb hc y)
    (fun y hy => by have : 0 < y := hy;positivity) hs]
  rw [step,primitive,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,div_self hb.ne']
  ring

end Cue.AbsoluteRadius
