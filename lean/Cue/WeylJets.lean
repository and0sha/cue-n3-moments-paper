import Cue.WeylDirections

/-! # The angular fields acting on the trace and determinant -/
noncomputable section
namespace Cue.WeylJets
open Complex Torus ZeroLocus AngleSmooth UnitaryRotation WeylCoordinates
  WeylDirections WeylWords
open AngleCubic (X root_nice ang_root mass)
open scoped ComplexConjugate

def along (v : Plane) := angular (i v) - angular (j v)
def center := angular 0 + angular 1 + angular 2

theorem cancel (v : Plane) : Cancel (along v) :=
  (angular_cancel _).sub (angular_cancel _)

theorem cancel_center : Cancel center :=
  ((angular_cancel _).add (angular_cancel _)).add (angular_cancel _)

theorem root (v : Plane) (k : Fin 3) :
    Jet (along v) (X k) (fun p => (if i v = k then X k p * I else 0) -
      (if j v = k then X k p * I else 0)) := by
  refine ⟨root_nice k,fun p => ?_⟩
  rw [dir,along,map_sub]
  exact congrArg₂ (· - ·) (ang_root (i v) k p) (ang_root (j v) k p)

theorem root_center (k : Fin 3) : Jet center (X k) (fun p => I*X k p) := by
  refine ⟨root_nice k,fun p => ?_⟩
  rw [dir,center,map_add,map_add]
  change dAngle 0 (X k) p + dAngle 1 (X k) p + dAngle 2 (X k) p = _
  rw [ang_root,ang_root,ang_root]
  fin_cases k <;> simp <;> ring

theorem trace (v : Plane) : Jet (along v) T (V v) := by
  refine (((root v 0).add (root v 1)).add (root v 2)).replace ?_
  intro p
  cases v <;> simp [V,i,j] <;> ring

theorem det (v : Plane) : Jet (along v) D (fun _ => 0) := by
  refine (((root v 0).mul (root v 1)).mul (root v 2)).replace ?_
  intro p
  cases v <;> simp [i,j] <;> ring_nf
  simp

theorem speed (v : Plane) : Jet (along v) (V v) (fun p => -P v p) := by
  refine (((root v (i v)).sub (root v (j v))).scale I).replace ?_
  intro p
  cases v <;> simp [P,i,j] <;> ring_nf <;> simp [I_sq] <;> ring

theorem trace_center : Jet center T (fun p => I*T p) :=
  (((root_center 0).add (root_center 1)).add (root_center 2)).replace (by
    intro p;unfold T;ring)

theorem det_center : Jet center D (fun p => (3*I)*D p) :=
  (((root_center 0).mul (root_center 1)).mul (root_center 2)).replace (by
    intro p;unfold WeylCoordinates.D;ring)

theorem central (a b : ℕ) :
    Jet center (fun p => D p^a * conj (D p)^b)
      (fun p => (3*I*((a:ℂ)-b)) * (D p^a * conj (D p)^b)) := by
  have hc : Jet center (fun p => conj (D p)) (fun p => (-3*I)*conj (D p)) :=
    det_center.star.replace (by intro p;simp only [map_mul,map_ofNat,conj_I];ring)
  exact ((det_center.eigen a).mul (hc.eigen b)).replace (by intro p;ring)

theorem monomial (v : Plane) (l m a b : ℕ) :
    Jet (along v) (fun p => word l m a b (T p) (D p))
      (fun p => dx l m a b (T p) (D p)*V v p + dy l m a b (T p) (D p)*conj (V v p)) := by
  have h := trace v
  have hd := det v
  refine ((((h.pow l).mul (h.star.pow m)).mul (hd.pow a)).mul (hd.star.pow b)).replace ?_
  intro p
  simp only [word,dx,dy,map_zero]
  ring

def dX (x d : ℂ) := -18*conj x + 12*x^2*conj d - 2*x*conj x^2
def dY (x d : ℂ) := -18*x + 12*conj x^2*d - 2*x^2*conj x

theorem weight {u : Point} {x d : Weight} (ht : Jet u T x) (hd : Jet u D d) :
    Jet u mass (fun p => dX (T p) (D p)*x p + dY (T p) (D p)*conj (x p) +
      4*T p^3*conj (d p) + 4*conj (T p)^3*d p) := by
  have hh := ((((constant u 27).sub ((ht.scale 18).mul ht.star)).add
    (((ht.pow 3).scale 4).mul hd.star)).add
    (((ht.star.pow 3).scale 4).mul hd)).sub ((ht.pow 2).mul (ht.star.pow 2))
  rw [show mass = _ from funext density_eq]
  apply hh.replace
  intro p
  norm_num [dX,dY]
  ring

theorem weight_center : Jet center mass (fun _ => 0) := by
  refine (weight trace_center det_center).replace ?_
  intro p
  simp only [dX,dY,map_mul,map_ofNat,conj_I]
  ring

end Cue.WeylJets
