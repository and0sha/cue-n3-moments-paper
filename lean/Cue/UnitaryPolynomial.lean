import Cue.UnitaryBase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Characteristic polynomial in the trace and determinant of U(3) -/
noncomputable section
namespace Cue.UnitaryPolynomial
open Complex Matrix UnitaryBase
open scoped Matrix ComplexConjugate

def Λ (A : U) (z : ℂ) := (1 - z • A.valᴴ : Mat).det
def form (z x d : ℂ) := 1 - z*conj x + z^2*(conj d*x) - z^3*conj d
def slope (z x d : ℂ) := -conj x + 2*z*(conj d*x) - 3*z^2*conj d

theorem adj (A : U) : A.val.adjugate = dt A • A.valᴴ := by
  have hu : A.val * A.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.property
  calc
    _ = A.val.adjugate * (A.val * A.valᴴ) := by rw [hu,mul_one]
    _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul,dt]

theorem pair (A : U) :
    entry 0 0 A*entry 1 1 A - entry 0 1 A*entry 1 0 A +
    (entry 0 0 A*entry 2 2 A - entry 0 2 A*entry 2 0 A) +
    (entry 1 1 A*entry 2 2 A - entry 1 2 A*entry 2 1 A) = dt A * conj (tr A) := by
  have he := congrArg Matrix.trace (adj A)
  rw [Matrix.trace_smul,Matrix.trace_conjTranspose,Matrix.adjugate_fin_three,Matrix.trace_fin_three] at he
  simp [smul_eq_mul] at he
  unfold entry tr
  rw [← he]
  ring

theorem expand (A : U) (z : ℂ) : Λ A z = form z (tr A) (dt A) := by
  have he := congrArg (starRingEnd ℂ) (pair A)
  simp only [map_mul,map_add,map_sub,conj_conj,entry] at he
  rw [Λ,form,← he,tr,dt,Matrix.trace_fin_three,Matrix.det_fin_three,Matrix.det_fin_three]
  simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.conjTranspose_apply,
    ← starRingEnd_apply]
  ring

theorem derivative (A : U) (z : ℂ) : HasDerivAt (Λ A) (slope z (tr A) (dt A)) z := by
  rw [show Λ A = (fun w => form w (tr A) (dt A)) from funext (expand A)]
  have h := hasDerivAt_id' z
  convert (((hasDerivAt_const z (1:ℂ)).sub (h.mul_const (conj (tr A)))).add
    ((h.fun_pow 2).mul_const (conj (dt A)*tr A))).sub ((h.fun_pow 3).mul_const (conj (dt A)))
    using 1
  simp only [slope]
  norm_num

end Cue.UnitaryPolynomial
