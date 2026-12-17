import Cue.AngleCubic
import Cue.WeylZero
import Cue.UnitaryRotation

/-! # Trace, determinant and Weyl density on the three-torus -/
noncomputable section
namespace Cue.WeylCoordinates
open Complex Torus ZeroLocus AngleSmooth AngleCubic UnitaryRotation
open scoped ComplexConjugate

def T (p : Point) := X 0 p + X 1 p + X 2 p
def D (p : Point) := X 0 p * X 1 p * X 2 p
def E (p : Point) := X 0 p * X 1 p + X 0 p * X 2 p + X 1 p * X 2 p
def delta (p : Point) := (X 0 p-X 1 p)*(X 0 p-X 2 p)*(X 1 p-X 2 p)
def density (x d : ℂ) := 27 - 18*x*conj x + 4*x^3*conj d +
  4*(conj x)^3*d - x^2*(conj x)^2

def V (v : Plane) (p : Point) := I*(X (i v) p - X (j v) p)
def P (v : Plane) (p : Point) := X (i v) p + X (j v) p

theorem niceT : Nice T := ((root_nice 0).add (root_nice 1)).add (root_nice 2)
theorem niceD : Nice D := ((root_nice 0).mul (root_nice 1)).mul (root_nice 2)

theorem niceV (v : Plane) : Nice (V v) :=
  (AngleSmooth.const I).mul ((root_nice _).sub (root_nice _))

theorem normD (p : Point) : D p * conj (D p) = 1 := by
  simp only [D,map_mul]
  calc
    _ = X 0 p * conj (X 0 p) * (X 1 p * conj (X 1 p)) * (X 2 p * conj (X 2 p)) := by ring
    _ = _ := by simp only [AngleCubic.unit,one_mul]

theorem second (p : Point) : D p * conj (T p) = E p := by
  simp only [D,T,E,map_add]
  linear_combination X 1 p*X 2 p*AngleCubic.unit 0 p +
    X 0 p*X 2 p*AngleCubic.unit 1 p + X 0 p*X 1 p*AngleCubic.unit 2 p

theorem delta_conj (p : Point) : conj (delta p) * D p ^ 2 = -delta p := by
  have h (i j : Fin 3) : conj (X i p-X j p)*(X i p*X j p) = -(X i p-X j p) := by
    rw [map_sub]
    linear_combination X j p*AngleCubic.unit i p - X i p*AngleCubic.unit j p
  calc
    _ = (conj (X 0 p-X 1 p)*(X 0 p*X 1 p)) *
        (conj (X 0 p-X 2 p)*(X 0 p*X 2 p)) *
        (conj (X 1 p-X 2 p)*(X 1 p*X 2 p)) := by
      simp only [delta,D,map_mul]
      ring
    _ = _ := by rw [h,h,h,delta];ring

theorem discriminant (p : Point) :
    27*D p^2 - 18*T p*E p*D p + 4*T p^3*D p + 4*E p^3 - T p^2*E p^2 = -(delta p)^2 := by
  unfold T D E delta
  ring

theorem density_eq (p : Point) : mass p = density (T p) (D p) := by
  have hm : mass p = delta p * conj (delta p) := by
    rw [Complex.mul_conj,← Complex.sq_norm]
    rfl
  have hn : D p ≠ 0 := left_ne_zero_of_mul (by rw [normD p];norm_num)
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [hm,mul_assoc,delta_conj,show delta p * -delta p = -(delta p)^2 by ring,
    ← discriminant,← second,density]
  linear_combination -4*T p^3*D p*normD p

end Cue.WeylCoordinates
