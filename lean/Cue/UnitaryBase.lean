import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Cue.WeylModel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The normalized Haar measure on genuine three by three unitary matrices -/
noncomputable section
namespace Cue.UnitaryBase
open MeasureTheory Complex Filter Set Matrix WeylModel
open scoped Topology ComplexConjugate Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev U := Matrix.unitaryGroup (Fin 3) ℂ

open scoped Matrix.Norms.Elementwise in
theorem compact : IsCompact (U : Set Mat) := by
  apply (isCompact_closedBall (0:Mat) 1).of_isClosed_subset isClosed_unitary
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hA

scoped instance : CompactSpace U := isCompact_iff_compactSpace.mp compact
scoped instance : MeasurableSpace U := borel U
scoped instance : BorelSpace U := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts U :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def μ : Measure U := Measure.haarMeasure whole

scoped instance : μ.IsHaarMeasure := by unfold μ; infer_instance
scoped instance : IsProbabilityMeasure μ :=
  ⟨Measure.haarMeasure_self (K₀ := whole)⟩

def tr (A : U) := A.val.trace
def dt (A : U) := A.val.det
def entry (i j : Fin 3) (A : U) := A.val i j

@[fun_prop] theorem ct : Continuous tr := by
  unfold tr
  exact continuous_subtype_val.matrix_trace

@[fun_prop] theorem cd : Continuous dt := by
  unfold dt
  exact continuous_subtype_val.matrix_det

@[fun_prop] theorem ce (i j : Fin 3) : Continuous (entry i j) := by
  unfold entry
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem unit (A : U) : dt A * conj (dt A) = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp A.property)
  simpa only [dt,Matrix.star_eq_conjTranspose,Matrix.det_mul,Matrix.det_conjTranspose,
    Matrix.det_one,starRingEnd_apply] using h

theorem mul (A B : U) : dt (A * B) = dt A * dt B := Matrix.det_mul _ _

def data : Model U where
  μ := μ
  fin := inferInstance
  K := univ
  compact := isCompact_univ
  carried := .of_forall fun _ => mem_univ _
  tr := tr
  dt := dt
  ct := ct
  cd := cd
  unit := unit

theorem translate (V : U) (f : U → ℂ) : (∫ A, f (V*A) ∂μ) = ∫ A, f A ∂μ :=
  integral_mul_left_eq_self f V

theorem mass : table data 0 0 0 0 = 1 := by
  change (∫ A, WeylWords.word 0 0 0 0 (tr A) (dt A) ∂μ) = 1
  simp [WeylWords.word]

end Cue.UnitaryBase
