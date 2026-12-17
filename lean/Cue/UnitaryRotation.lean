import Cue.UnitaryBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-! # Three two-coordinate subgroups in each coordinate plane -/
noncomputable section
namespace Cue.UnitaryRotation
open Complex Matrix UnitaryBase
open scoped Matrix ComplexConjugate

inductive Plane | p01 | p02 | p12
inductive Axis | phase | skew | imag
open Plane Axis

def i : Plane → Fin 3
  | p01 | p02 => 0
  | p12 => 1

def j : Plane → Fin 3
  | p01 => 1
  | p02 | p12 => 2

def block (v : Plane) (a b : ℂ) : Mat :=
  match v with
  | p01 => !![a,b,0; -conj b,conj a,0; 0,0,1]
  | p02 => !![a,0,b; 0,1,0; -conj b,0,conj a]
  | p12 => !![1,0,0; 0,a,b; 0,-conj b,conj a]

set_option maxHeartbeats 800000 in
theorem unit (v : Plane) {a b : ℂ} (h : a*conj a + b*conj b = 1) :
    block v a b ∈ U := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext k l
  cases v <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Fin.sum_univ_succ,
      block,← starRingEnd_apply] <;> first | exact h | ring1 | linear_combination h

theorem determinant (v : Plane) {a b : ℂ} (h : a*conj a + b*conj b = 1) :
    (block v a b).det = 1 := by
  cases v <;> simp [block,Matrix.det_fin_three] <;> linear_combination h

def C (t : ℝ) : ℂ := Real.cos t
def S (t : ℝ) : ℂ := Real.sin t

def fst (r : Axis) (t : ℝ) :=
  match r with
  | phase => C t + I*S t
  | skew | imag => C t

def snd (r : Axis) (t : ℝ) :=
  match r with
  | phase => 0
  | skew => S t
  | imag => I*S t

@[simp] theorem starC (t : ℝ) : conj (C t) = C t := conj_ofReal _
@[simp] theorem starS (t : ℝ) : conj (S t) = S t := conj_ofReal _

theorem circle (r : Axis) (t : ℝ) :
    fst r t * conj (fst r t) + snd r t * conj (snd r t) = 1 := by
  have h : S t ^ 2 + C t ^ 2 = 1 := by
    unfold C S
    exact_mod_cast Real.sin_sq_add_cos_sq t
  cases r <;> simp [fst,snd] <;>
    first | linear_combination h | linear_combination h - S t ^ 2 * Complex.I_sq

def turn (v : Plane) (r : Axis) (t : ℝ) : U :=
  ⟨block v (fst r t) (snd r t),unit v (circle r t)⟩

theorem det_turn (v : Plane) (r : Axis) (t : ℝ) : dt (turn v r t) = 1 :=
  determinant v (circle r t)

def pair (v : Plane) (A : U) := entry (i v) (i v) A + entry (j v) (j v) A

def speed (v : Plane) (r : Axis) (A : U) :=
  match r with
  | phase => I*(entry (i v) (i v) A - entry (j v) (j v) A)
  | skew => entry (j v) (i v) A - entry (i v) (j v) A
  | imag => I*(entry (j v) (i v) A + entry (i v) (j v) A)

@[fun_prop] theorem cp (v : Plane) : Continuous (pair v) := (ce _ _).add (ce _ _)

@[fun_prop] theorem cv (v : Plane) (r : Axis) : Continuous (speed v r) := by
  cases r <;> unfold speed <;> fun_prop

theorem product (v : Plane) (r : Axis) (t : ℝ) (A : U) :
    (turn v r t * A).val = block v (fst r t) (snd r t) * A.val := rfl

set_option maxHeartbeats 1200000 in
theorem trace (v : Plane) (r : Axis) (t : ℝ) (A : U) :
    tr (turn v r t * A) = tr A + (C t - 1)*pair v A + S t*speed v r A := by
  unfold tr
  rw [product]
  cases v <;> cases r <;>
    simp [Matrix.trace_fin_three,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,block,fst,snd,
      pair,speed,entry,i,j] <;> ring

set_option maxHeartbeats 1200000 in
theorem velocity (v : Plane) (r : Axis) (t : ℝ) (A : U) :
    speed v r (turn v r t * A) = C t*speed v r A - S t*pair v A := by
  cases v <;> cases r <;>
    simp only [speed,entry,product] <;>
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,block,fst,snd,pair,entry,i,j] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end Cue.UnitaryRotation
