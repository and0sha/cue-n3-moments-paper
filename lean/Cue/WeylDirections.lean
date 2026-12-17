import Cue.WeylCoordinates

/-! # Directional calculus and cancellation on the angular cube -/
noncomputable section
namespace Cue.WeylDirections
open Complex Torus ZeroLocus AngleSmooth AngleCubic MeasureTheory WeylZero
open scoped ComplexConjugate

def dir (u : Point) (F : Weight) (p : Point) := fderiv ℝ F p u

structure Jet (u : Point) (F G : Weight) : Prop where
  nice : Nice F
  value : ∀ p, dir u F p = G p

variable {u : Point} {F G H J L : Weight}

theorem make (u : Point) (hf : Nice F) : Jet u F (dir u F) := ⟨hf,fun _ => rfl⟩

theorem Jet.replace (hf : Jet u F G) (h : ∀ p, G p = L p) : Jet u F L :=
  ⟨hf.nice,fun p => (hf.value p).trans (h p)⟩

theorem constant (u : Point) (z : ℂ) : Jet u (fun _ => z) (fun _ => 0) :=
  ⟨AngleSmooth.const z,by intro p;simp [dir]⟩

theorem Jet.mul (hf : Jet u F G) (hh : Jet u H J) :
    Jet u (fun p => F p * H p) (fun p => G p * H p + F p * J p) := by
  refine ⟨hf.nice.mul hh.nice,fun p => ?_⟩
  change dir u (F*H) p = _
  rw [← hf.value,← hh.value]
  simp only [dir,fderiv_mul (hf.nice.diff p) (hh.nice.diff p),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem Jet.add (hf : Jet u F G) (hh : Jet u H J) :
    Jet u (fun p => F p + H p) (fun p => G p + J p) := by
  refine ⟨hf.nice.add hh.nice,fun p => ?_⟩
  change dir u (F+H) p = _
  rw [← hf.value,← hh.value]
  simp only [dir,fderiv_add (hf.nice.diff p) (hh.nice.diff p),ContinuousLinearMap.add_apply]

theorem Jet.sub (hf : Jet u F G) (hh : Jet u H J) :
    Jet u (fun p => F p - H p) (fun p => G p - J p) := by
  refine ⟨hf.nice.sub hh.nice,fun p => ?_⟩
  change dir u (F-H) p = _
  rw [← hf.value,← hh.value]
  simp only [dir,fderiv_sub (hf.nice.diff p) (hh.nice.diff p),ContinuousLinearMap.sub_apply]

theorem Jet.star (hf : Jet u F G) :
    Jet u (fun p => conj (F p)) (fun p => conj (G p)) := by
  refine ⟨hf.nice.star,fun p => ?_⟩
  change dir u (conjCLE.toContinuousLinearMap ∘ F) p = _
  rw [← hf.value,dir,(conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
    (hf.nice.diff p).hasFDerivAt).fderiv]
  rfl

theorem Jet.pow (hf : Jet u F G) (n : ℕ) :
    Jet u (fun p => F p ^ n) (fun p => n * F p ^ (n-1) * G p) := by
  induction n with
  | zero => simpa using constant u (1:ℂ)
  | succ n ih =>
    simp only [pow_succ,Nat.add_sub_cancel]
    refine (ih.mul hf).replace ?_
    intro p
    cases n <;> simp only [Nat.cast_succ,Nat.cast_zero,Nat.add_sub_cancel,pow_succ] <;> ring

theorem Jet.scale (hf : Jet u F G) (z : ℂ) :
    Jet u (fun p => z * F p) (fun p => z * G p) :=
  ((constant u z).mul hf).replace (by intro p;ring)

theorem Jet.eigen {z : ℂ} (hf : Jet u F (fun p => z*F p)) (n : ℕ) :
    Jet u (fun p => F p ^ n) (fun p => n * z * F p ^ n) := by
  refine (hf.pow n).replace ?_
  intro p
  cases n <;> simp only [Nat.cast_succ,Nat.cast_zero,Nat.add_sub_cancel,pow_succ] <;> ring

def Cancel (u : Point) :=
  ∀ F : Weight, Nice F → ZeroMean (volume.restrict cube) (fun a => dir u F (0,a))

theorem angular_cancel (i : Fin 3) : Cancel (angular i) := by
  intro F hf
  exact ⟨angular_integrable cube_compact (hf.angle i).smooth.continuous 0,hf.cancel i 0⟩

theorem Cancel.add {v : Point} (hu : Cancel u) (hv : Cancel v) : Cancel (u+v) := by
  intro F hf
  exact ((hu F hf).add (hv F hf)).replace (by intro a;simp [dir])

theorem Cancel.sub {v : Point} (hu : Cancel u) (hv : Cancel v) : Cancel (u-v) := by
  intro F hf
  exact ((hu F hf).sub (hv F hf)).replace (by intro a;simp [dir])

theorem Jet.cancel (hf : Jet u F G) (hu : Cancel u) :
    ZeroMean (volume.restrict cube) (fun a => G (0,a)) :=
  (hu F hf.nice).replace (fun _ => hf.value _)

end Cue.WeylDirections
