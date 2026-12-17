import Cue.WeylJets

/-! # Contractions and the density correction in Weyl coordinates -/
noncomputable section
namespace Cue.WeylDrift
open Complex Torus AngleSmooth UnitaryRotation WeylCoordinates
  WeylDirections WeylWords WeylJets
open AngleCubic (X mass)
open ZeroLocus (Point)
open UnitaryRotation.Plane
open scoped ComplexConjugate

def total (f : Plane → ℂ) := 2*f p01 + 2*f p02 + 2*f p12

theorem pairs (p : Point) : total (fun v => P v p) = 4*T p := by
  simp only [total,P,i,j,T]
  ring

theorem squares (p : Point) : total (fun v => (V v p)^2) = xx (T p) (D p) := by
  rw [xx,mul_assoc 12,second]
  simp only [total,V,i,j,mul_pow,I_sq,T,E]
  ring

theorem mixed (p : Point) : total (fun v => V v p * conj (V v p)) = xy (T p) := by
  have h (z : ℂ) : I*z * conj (I*z) = z*conj z := by
    rw [map_mul,conj_I];linear_combination -z*conj z*I_sq
  simp only [total,V,i,j,h,xy,map_add,map_sub,T]
  linear_combination 6*AngleCubic.unit 0 p + 6*AngleCubic.unit 1 p + 6*AngleCubic.unit 2 p

theorem density_derivative (x d : ℂ) (hd : d*conj d = 1) :
    xx x d * dX x d + xy x * dY x d = -12*x*density x d := by
  unfold xx xy dX dY density
  linear_combination 144*x^2*conj x*hd

structure Drift (c : ℂ) (W : Weight) : Prop where
  nice : Nice W
  rate : ∀ p, total (fun v => V v p * dir (along v) W p) = -(c-4)*T p*W p

theorem flat : Drift 4 (fun _ => 1) := by
  refine ⟨AngleSmooth.const 1,fun p => ?_⟩
  simp [total,dir]

theorem weighted : Drift 16 mass := by
  refine ⟨AngleCubic.mass_nice,fun p => ?_⟩
  have he (v : Plane) : dir (along v) mass p =
      dX (T p) (D p)*V v p + dY (T p) (D p)*conj (V v p) := by
    simpa only [map_zero,mul_zero,add_zero] using (weight (WeylJets.trace v) (det v)).value p
  calc
    _ = total (fun v => (V v p)^2)*dX (T p) (D p) +
          total (fun v => V v p * conj (V v p))*dY (T p) (D p) := by
      simp only [total,he]
      ring
    _ = _ := by rw [squares,mixed,density_derivative _ _ (normD p),density_eq];ring

theorem variation {c : ℂ} {W : Weight} (h : Drift c W) (p : Point) (Z A B : ℂ) :
    total (fun v => (-P v p*Z + V v p*(A*V v p + B*conj (V v p)))*W p +
      V v p*Z*dir (along v) W p) =
    (-c*T p*Z + xx (T p) (D p)*A + xy (T p)*B)*W p := by
  calc
    _ = (-total (fun v => P v p)*Z + total (fun v => (V v p)^2)*A +
      total (fun v => V v p * conj (V v p))*B)*W p +
      total (fun v => V v p * dir (along v) W p)*Z := by
        unfold total
        ring
    _ = _ := by rw [pairs,squares,mixed,h.rate];ring

end Cue.WeylDrift
