import Cue.Physical

/-! # The angular differential at a critical point of a cubic

All three angular minors cannot vanish together with the cubic derivative
at a real radius outside the two exceptional squared radii. Distinct and
repeated eigenvalues are treated algebraically, including 4 r² = 1. -/
noncomputable section
namespace Cue.AngleRank
open Complex
open scoped ComplexConjugate

def cubic (r x y z : ℂ) := 3*r^2 - 2*r*(x+y+z) + (x*y+x*z+y*z)
def A (r x y z : ℂ) := x*(y+z-2*r)
def B (r _x y z : ℂ) := y+z-2*r*y*z
def det (a b : ℂ) := a*conj b - b*conj a

variable {r x y z : ℂ}

theorem other (hr : conj r = r) (hx : x * conj x = 1)
    (hy : y * conj y = 1) (hz : z * conj z = 1) :
    x*y*z * conj (A r x y z) = B r x y z := by
  simp only [A,B,map_mul,map_sub,map_add,map_ofNat,hr]
  linear_combination y*z*(conj y+conj z-2*r)*hx + z*hy + y*hz

theorem repeated (hr : conj r = r) (h₁ : r^2 ≠ 1) (h₃ : 9*r^2 ≠ 1)
    (hx : x*conj x = 1) (hz : z*conj z = 1)
    (hp : cubic r x x z = 0) (hm : det (A r x x z) (A r z x x) = 0) : False := by
  have hxr : x ≠ r := by
    rintro rfl
    rw [hr] at hx
    exact h₁ (by rwa [sq])
  have hf : (x-r)*(x+2*z-3*r) = 0 := by unfold cubic at hp; linear_combination hp
  have hl := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hxr)
  have hne : x-z ≠ 0 := by
    intro h
    apply hxr
    linear_combination (hl+2*h)/3
  have ha : 3*A r x x z = x*(x-z) := by unfold A; linear_combination 2*x*hl
  have hb : 3*A r z x x = 4*z*(x-z) := by unfold A; linear_combination 2*z*hl
  have hh : det (3*A r x x z) (3*A r z x x) = 0 := by
    simp only [det,map_mul,map_ofNat] at *
    linear_combination 9*hm
  rw [ha,hb] at hh
  have hd : (x-z)*conj (x-z)*(x*conj z-z*conj x) = 0 := by
    simp only [det,map_mul,map_ofNat] at hh
    linear_combination hh/4
  have he := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hne ((map_ne_zero _).mpr hne))
  have hu : (x-z)*(x+z) = 0 := by
    linear_combination x*z*he - x^2*hz + z^2*hx
  have hv := (mul_eq_zero.mp hu).resolve_left hne
  have hw : z = 3*r := by linear_combination hl - hv
  rw [hw,map_mul,map_ofNat,hr] at hz
  apply h₃
  linear_combination hz

theorem distinct (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : cubic r x y z = 0)
    (m₁ : A r x y z * B r y x z - A r y x z * B r x y z = 0)
    (m₂ : A r x y z * B r z x y - A r z x y * B r x y z = 0)
    (m₃ : A r y x z * B r z x y - A r z x y * B r y x z = 0) : False := by
  have hd : (x-y)*(x-z)*(y-z)*(1-4*r^2) = 0 := by
    unfold A B at *
    linear_combination m₁ - m₂ + m₃
  have hu := (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz))
  have hr : 6*r^3 ≠ 0 := by
    have h : r ≠ 0 := by rintro rfl; norm_num at hu
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)
  have e (u v w : ℂ) (h : cubic r u v w = 0) :
      B r u v w = 2*r*A r u v w + 6*r^3 := by
    unfold A B
    unfold cubic at h
    linear_combination -2*r*h + (v+w)*hu
  rw [e _ _ _ hp,e y x z (by unfold cubic at *;linear_combination hp)] at m₁
  rw [e _ _ _ hp,e z x y (by unfold cubic at *;linear_combination hp)] at m₂
  have h₁ : 6*r^3*((x-y)*(z-2*r)) = 0 := by unfold A at m₁;linear_combination m₁
  have h₂ : 6*r^3*((x-z)*(y-2*r)) = 0 := by unfold A at m₂;linear_combination m₂
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hr)).resolve_left (sub_ne_zero.mpr hxy)
  have hy := (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hr)).resolve_left (sub_ne_zero.mpr hxz)
  exact hyz ((sub_eq_zero.mp hy).trans (sub_eq_zero.mp hz).symm)

theorem rank (hr : conj r = r) (h₁ : r^2 ≠ 1) (h₃ : 9*r^2 ≠ 1)
    (hx : x*conj x = 1) (hy : y*conj y = 1) (hz : z*conj z = 1)
    (hp : cubic r x y z = 0)
    (m₁ : det (A r x y z) (A r y x z) = 0)
    (m₂ : det (A r x y z) (A r z x y) = 0)
    (m₃ : det (A r y x z) (A r z x y) = 0) : False := by
  by_cases hxy : x = y
  · subst y
    exact repeated hr h₁ h₃ hx hz hp m₂
  by_cases hxz : x = z
  · subst z
    apply repeated hr h₁ h₃ hx hy
    · unfold cubic at *;linear_combination hp
    · simpa only [A,add_comm y x] using m₁
  by_cases hyz : y = z
  · subst z
    apply repeated hr h₁ h₃ hy hx
    · unfold cubic at *;linear_combination hp
    · unfold det A at m₁ ⊢
      rw [add_comm x y] at m₁
      linear_combination -m₁
  have bx := other hr hx hy hz
  have by' : x*y*z * conj (A r y x z) = B r y x z := by
    rw [mul_comm x y,other hr hy hx hz]
  have bz : x*y*z * conj (A r z x y) = B r z x y := by
    rw [show x*y*z = z*x*y by ring,other hr hz hx hy]
  refine distinct hxy hxz hyz hp ?_ ?_ ?_
  · rw [← bx,← by'];unfold det at m₁;linear_combination x*y*z*m₁
  · rw [← bx,← bz];unfold det at m₂;linear_combination x*y*z*m₂
  · rw [← by',← bz];unfold det at m₃;linear_combination x*y*z*m₃

end Cue.AngleRank
