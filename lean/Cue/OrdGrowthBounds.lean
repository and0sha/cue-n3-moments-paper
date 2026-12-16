import Cue.OrdGrowthGeom
import Cue.SeriesLowerCore

/-! # The angular density on the strip at the radial scale -/
noncomputable section
namespace Cue.OrdGrowthBounds
open FirstBound FirstCenter OrdGrowthGeom SeriesLowerCore Set Complex
open scoped Real

variable {x y z t h r : ℝ}

theorem term (ht : 0 < t) (hh : 0 < h) (hl : h ≤ t)
    (hr : 5*Real.sqrt t ≤ 1) (hx : |x| ≤ 5*Real.sqrt t) (hy : |y| ≤ 5*Real.sqrt t) :
    ‖shifted h x * shifted h y + ((x*y:ℝ):ℂ)‖ ≤ 936*t*Real.sqrt t := by
  have hs : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg t]
  have hy' : ‖shifted h y‖ ≤ 31*Real.sqrt t := by
    have hb := norm_sub_le (shifted h y + I*y) (I*y)
    simp only [add_sub_cancel_right,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs] at hb
    linarith [shift_bound ht hh hl hy hr]
  have he : shifted h x * shifted h y + ((x*y:ℝ):ℂ) =
      (shifted h x + I*x) * shifted h y - (I*x) * (shifted h y + I*y) := by
    rw [ofReal_mul, mul_add (I*(x:ℂ)),mul_mul_mul_comm I (x:ℂ) I (y:ℂ), I_mul_I]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul I,norm_I,one_mul,norm_real,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (shift_bound ht hh hl hx hr) hy' (norm_nonneg _) (by positivity))
    (mul_le_mul hx (shift_bound ht hh hl hy hr) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem denom (ht : 0 < t) (hh : 0 < h) (hl : h ≤ t) (hr : 5*Real.sqrt t ≤ 1)
    (hx : |x| ≤ 5*Real.sqrt t) (hy : |y| ≤ 5*Real.sqrt t) (hz : |z| ≤ 5*Real.sqrt t)
    (ha : |x*y + x*z + y*z| ≤ 6*t*Real.sqrt t) :
    ‖D (shifted h) (x,y,z)‖ ≤ 3000*t*Real.sqrt t := by
  let f (u v : ℝ) := shifted h u * shifted h v + ((u*v:ℝ):ℂ)
  have he : D (shifted h) (x,y,z) =
      f x y + f x z + f y z - ((x*y+x*z+y*z:ℝ):ℂ) := by
    simp only [D,second,f,ofReal_add]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_real,Real.norm_eq_abs]
  apply (add_le_add (norm_add_le_of_le (norm_add_le_of_le (term ht hh hl hr hx hy)
    (term ht hh hl hr hx hz)) (term ht hh hl hr hy hz)) ha).trans
  linarith [show 0 ≤ t*Real.sqrt t by positivity]

theorem vand (hr : 0 < r) (h : ℝ)
    (ha : |x-y| ≤ π ∧ r ≤ |x-y|) (hb : |x-z| ≤ π ∧ r ≤ |x-z|)
    (hc : |y-z| ≤ π ∧ r ≤ |y-z|) :
    (r/2)^6 ≤ ‖V (shifted h) (x,y,z)‖^2 := by
  have hs {u v : ℝ} (hu : |u-v| ≤ π ∧ r ≤ |u-v|) :
      r/2 ≤ ‖shifted h u - shifted h v‖ :=
    (div_le_div_of_nonneg_right hu.2 (by norm_num : (0:ℝ) ≤ 2)).trans (chord hu.1)
  simp only [V,gap,norm_mul]
  rw [show (r/2)^6 = (r/2 * (r/2) * (r/2))^2 by ring]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul (hs ha) (hs hb) (by positivity) (norm_nonneg _))
      (hs hc) (by positivity) (by positivity)) _

def B (t : ℝ) := ((3000*t*Real.sqrt t)^6)⁻¹ * (Real.sqrt t/2)^6

theorem density (ht : 0 < t) (hh : 0 < h) (hl : h ≤ t) (hr : 5*Real.sqrt t ≤ 1)
    (hx : x ∈ Icc (Real.sqrt t) (2*Real.sqrt t))
    (hy : y ∈ Icc (3*Real.sqrt t) (4*Real.sqrt t))
    (hz : z ∈ Icc (mid x y - t) (mid x y)) :
    B t ≤ ‖D (shifted h) (x,y,z)‖ ^ (2*(-3:ℝ)) * ‖V (shifted h) (x,y,z)‖^2 := by
  have hp := Real.sqrt_pos_of_pos ht
  have hs : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le]
  obtain ⟨a,b,c,p,q,s⟩ := sides hp hr hs hx hy hz
  rw [show (2:ℝ)*(-3) = -((6:ℕ):ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  refine mul_le_mul ?_ (vand hp h p q s) (by positivity) (by positivity)
  exact inv_anti₀ (pow_pos (positive hh (x,y,z)) 6)
    (pow_le_pow_left₀ (norm_nonneg _) (denom ht hh hl hr a b c (cancel hp ht hx hy hz)) _)

end Cue.OrdGrowthBounds
