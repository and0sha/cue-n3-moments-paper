import Cue.UnitaryPolynomial
import Cue.UnitaryRotation

/-! # Contractions of the nine special-unitary directions

Count diagonal differences twice and each off-diagonal direction
three times. This avoids square roots in the quadratic contractions. -/
noncomputable section
namespace Cue.UnitaryContractions
open Complex Matrix UnitaryBase UnitaryRotation WeylWords
open UnitaryRotation.Plane UnitaryRotation.Axis
open scoped Matrix ComplexConjugate

def blockSum (f : Plane → Axis → ℂ) (v : Plane) :=
  2*f v phase + 3*f v skew + 3*f v imag

def total (f : Plane → Axis → ℂ) :=
  blockSum f p01 + blockSum f p02 + blockSum f p12

theorem squares (A : U) :
    total (fun v r => (speed v r A)^2) = xx (tr A) (dt A) := by
  rw [xx,mul_assoc 12,← UnitaryPolynomial.pair]
  simp only [total,blockSum,speed,i,j,mul_pow,I_sq,tr,entry,Matrix.trace_fin_three]
  ring

theorem row (A : U) (k : Fin 3) :
    entry k 0 A*conj (entry k 0 A) + entry k 1 A*conj (entry k 1 A) +
      entry k 2 A*conj (entry k 2 A) = 1 := by
  have h : A.val * A.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.property
  have he := congrArg (fun B : Mat => B k k) h
  simpa [Matrix.mul_apply,Fin.sum_univ_succ,entry,← starRingEnd_apply,add_assoc] using he

set_option maxHeartbeats 700000 in
theorem mixed (A : U) :
    total (fun v r => speed v r A * conj (speed v r A)) = xy (tr A) := by
  have h (z : ℂ) : I*z * conj (I*z) = z*conj z := by
    rw [map_mul,conj_I];linear_combination -z*conj z*I_sq
  simp only [total,blockSum,speed,i,j,h,xy,map_add,map_sub,tr,Matrix.trace_fin_three]
  have hr := row A
  unfold entry at *
  linear_combination 6*hr 0 + 6*hr 1 + 6*hr 2

theorem diagonal (A : U) : total (fun v _ => pair v A) = 16*tr A := by
  simp only [total,blockSum,pair,i,j,entry,tr,Matrix.trace_fin_three]
  ring

def variation (X Y Z P V : ℂ) := -P * X + V * (Y*V + Z*conj V)

theorem combine (A : U) (X Y Z : ℂ) :
    total (fun v r => variation X Y Z (pair v A) (speed v r A)) =
      -16*tr A*X + xx (tr A) (dt A)*Y + xy (tr A)*Z := by
  calc
    _ = -total (fun v _ => pair v A) * X +
        total (fun v r => (speed v r A)^2) * Y +
        total (fun v r => speed v r A * conj (speed v r A)) * Z := by
      simp only [total,blockSum,variation]
      ring
    _ = _ := by rw [diagonal,squares,mixed];ring

end Cue.UnitaryContractions
