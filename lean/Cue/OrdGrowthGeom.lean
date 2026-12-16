import Cue.FirstCenter

/-! # A strip of width t about the vanishing quadratic form

The first two angles are positive and separated at scale √t.
For each of them the third interval is placed on the negative side
of the solution of xy + xz + yz = 0. -/
noncomputable section
namespace Cue.OrdGrowthGeom
open FirstCenter FirstBound Set
open scoped Real

def mid (x y : ℝ) := -(x*y)/(x+y)

variable {r t x y z h : ℝ}

theorem middle (hr : 0 < r) (hx : x ∈ Icc r (2*r)) (hy : y ∈ Icc (3*r) (4*r)) :
    -2*r ≤ mid x y ∧ mid x y ≤ 0 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have hp := hr.trans_le hx
  have hq : 0 < y := by linarith
  unfold mid
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith
  · nlinarith

theorem cancel (hr : 0 < r) (ht : 0 < t)
    (hx : x ∈ Icc r (2*r)) (hy : y ∈ Icc (3*r) (4*r))
    (hz : z ∈ Icc (mid x y - t) (mid x y)) :
    |x*y + x*z + y*z| ≤ 6*t*r := by
  have hp : 0 < x+y := by linarith [hx.1,hy.1]
  have he : x*y + x*z + y*z = (z-mid x y)*(x+y) := by
    rw [mid,sub_mul,div_mul_cancel₀ _ hp.ne']
    ring
  have hb : |z-mid x y| ≤ t := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [he,abs_mul,abs_of_pos hp]
  have hq : x+y ≤ 6*r := by linarith [hx.2,hy.2]
  exact (mul_le_mul hb hq hp.le ht.le).trans_eq (by ring)

theorem sides (hr : 0 < r) (hs : 5*r ≤ 1) (ht : t ≤ r)
    (hx : x ∈ Icc r (2*r)) (hy : y ∈ Icc (3*r) (4*r))
    (hz : z ∈ Icc (mid x y - t) (mid x y)) :
    |x| ≤ 5*r ∧ |y| ≤ 5*r ∧ |z| ≤ 5*r ∧
      (|x-y| ≤ π ∧ r ≤ |x-y|) ∧ (|x-z| ≤ π ∧ r ≤ |x-z|) ∧
      (|y-z| ≤ π ∧ r ≤ |y-z|) := by
  obtain ⟨hl,hu⟩ := middle hr hx hy
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  rcases hz with ⟨hz,hz'⟩
  rw [abs_of_pos (show 0 < x by linarith),abs_of_pos (show 0 < y by linarith),
    abs_of_nonpos (show z ≤ 0 by linarith),abs_of_neg (show x-y < 0 by linarith),
    abs_of_pos (show 0 < x-z by linarith),abs_of_pos (show 0 < y-z by linarith)]
  refine ⟨by linarith,?_⟩
  refine ⟨by linarith,?_⟩
  refine ⟨by linarith,?_⟩
  have hπ := Real.two_le_pi
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem positive (hh : 0 < h) (p : ZeroLocus.Angles) : 0 < ‖D (shifted h) p‖ := by
  have he (x : ℝ) : shifted h x = (h:ℂ) * scaled h (x/h) := by
    rw [scaled,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
    rfl
  have hm : D (shifted h) p = (h:ℂ)^2 *
      D (scaled h) (p.1/h,p.2.1/h,p.2.2/h) := by
    simp only [D,second,he]
    ring
  rw [hm,norm_mul,norm_pow,Complex.norm_of_nonneg hh.le]
  exact mul_pos (pow_pos hh _) (zero_lt_one.trans_le (distances (real_scaled hh) _).1)

end Cue.OrdGrowthGeom
