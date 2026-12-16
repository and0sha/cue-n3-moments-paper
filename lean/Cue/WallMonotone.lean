import Cue.WallCut

/-! # Strict radial increase of the squared derivative outside the unit disk

Write x, y, z for the differences of the current radius and the three
unit eigenvalues. Their real parts are nonnegative. On replacing each
difference by its translate by h, the change in |xy + yz + zx|² has
nonnegative coefficients in h, and its leading coefficient is 9. -/
noncomputable section
namespace Cue.WallMonotone
open Complex Physical PairChart WeylAE
open ZeroLocus hiding B D
open scoped Real

def E (x y z : ℂ) := x*y + y*z + z*x

def P (x y z : ℂ) := x.re*y.re + y.re*z.re + z.re*x.re

def Q (b c : ℝ) := b^2 + b*c + c^2

theorem Q_nonneg (b c : ℝ) : 0 ≤ Q b c := by
  unfold Q
  nlinarith [sq_nonneg (b+c),sq_nonneg b,sq_nonneg c]

def linear (x y z : ℂ) :=
  4 * ((x.re + y.re + z.re) * P x y z + x.re * Q y.im z.im +
    y.re * Q z.im x.im + z.re * Q x.im y.im)

def quadratic (x y z : ℂ) :=
  4 * (x.re+y.re+z.re)^2 + 6 * P x y z + (x.im+y.im+z.im)^2 +
    3 * (x.im^2+y.im^2+z.im^2)

theorem increment (x y z : ℂ) (h : ℝ) :
    ‖E (x+h) (y+h) (z+h)‖^2 =
      ‖E x y z‖^2 + linear x y z * h + quadratic x y z * h^2 +
        12 * (x.re + y.re + z.re) * h^3 + 9*h^4 := by
  simp only [E,linear,quadratic,P,Q,Complex.sq_norm,normSq_apply,add_re,add_im,
    mul_re,mul_im,ofReal_re,ofReal_im,add_zero]
  ring

private theorem growth {x y z : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (hz : 0 ≤ z.re) {h : ℝ} (hh : 0 ≤ h) :
    ‖E x y z‖^2 + 9*h^4 ≤ ‖E (x+h) (y+h) (z+h)‖^2 := by
  have hp : 0 ≤ P x y z := by unfold P; positivity
  have hl : 0 ≤ linear x y z := by
    have h₁ := Q_nonneg y.im z.im
    have h₂ := Q_nonneg z.im x.im
    have h₃ := Q_nonneg x.im y.im
    unfold linear
    positivity
  have hq : 0 ≤ quadratic x y z := by unfold quadratic; positivity
  rw [increment]
  exact add_le_add_left (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    (by positivity)) _

theorem cubic_eq (a : Angles) (r : ℝ) :
    deriv (cubic a) r = E (r - unit a.1) (r - unit a.2.1) (r - unit a.2.2) := by
  rw [(cubic_deriv _ _).deriv]
  simp only [E,e₁,e₂,x₁,x₂,x₃,unit]
  ring

/-- A quantitative comparison for all three angles, including collisions. -/
theorem lower (a : Angles) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    B s a + 9 * (√t - √s)^4 ≤ B t a := by
  have hr : 1 ≤ √s := by simpa using Real.sqrt_le_sqrt hs
  have hnon (u : ℝ) : 0 ≤ ((√s:ℂ) - unit u).re := by
    rw [sub_re,ofReal_re]
    exact sub_nonneg.mpr ((re_le_norm _).trans ((unit_norm u).le.trans hr))
  have hg := growth (hnon a.1) (hnon a.2.1) (hnon a.2.2)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
  have hshift (u : ℝ) : ((√s:ℂ) - unit u) + ((√t - √s:ℝ):ℂ) = (√t:ℂ) - unit u := by
    rw [ofReal_sub]
    ring
  simp only [hshift] at hg
  simp only [B,deriv_norm,cubic_eq]
  exact hg

theorem mono (a : Angles) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    B s a ≤ B t a :=
  (le_add_of_nonneg_right (by positivity)).trans (lower a hs hst)

theorem strict (a : Angles) {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) :
    B s a < B t a := by
  have hh : 0 < √t - √s :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) hst)
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (lower a hs hst.le)

theorem pos (a : Angles) {s : ℝ} (hs : 1 < s) : 0 < B s a :=
  lt_of_le_of_lt (sq_nonneg _) (strict a le_rfl hs)

theorem regular (a : Angles) (h : B 1 a = 0) : D a = 0 := by
  rw [B,deriv_norm,Real.sqrt_one,ofReal_one,sq_eq_zero_iff,norm_eq_zero] at h
  change ((‖(unit a.1 - unit a.2.1) * (unit a.1 - unit a.2.2) *
    (unit a.2.1 - unit a.2.2)‖^2 : ℝ) : ℂ) = 0
  rcases (WallCut.roots a).mp h with (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;> simp [← ha,← hb]

end Cue.WallMonotone
