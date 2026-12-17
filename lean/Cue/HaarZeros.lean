import Cue.MatrixWeyl
import Cue.AngleZero

/-! # Null sets in the definition of the matrix moment

For every fixed complex argument, including points on the unit circle,
the derivative vanishes with Haar probability zero. The integral and
its absolute convergence are independent of the convention at zero. -/
noncomputable section
namespace Cue.HaarZeros
open Complex MeasureTheory Filter Set MatrixWeyl
open scoped UnitaryBase
open UnitaryBase (μ U)
open ZeroLocus (Angles)
open scoped Topology ComplexConjugate

theorem angles (z : ℂ) : ∀ᵐ a : Angles, S z a ≠ 0 := by
  filter_upwards [AngleZero.angular z] with a ha
  rw [S,Physical.deriv_norm]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)

theorem nonzero (z : ℂ) : ∀ᵐ A ∂μ, R z A ≠ 0 := by
  have h : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0:ℝ)).compl
  rw [← ae_map_iff (cr z).measurable.aemeasurable h,law,
    ae_map_iff (cs z).measurable.aemeasurable h]
  exact (ae_restrict_of_ae (angles z)).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem derivative (z : ℂ) : ∀ᵐ A ∂μ, deriv (UnitaryPolynomial.Λ A) z ≠ 0 := by
  filter_upwards [nonzero z] with A ha
  intro he
  exact ha (by simp [R,he])

theorem convention (k z : ℂ) (f : ℝ → ℂ)
    (he : ∀ t : ℝ, 0 < t → f t = (t:ℂ)^k) :
    (Integrable (fun A => f (R z A)) μ ↔ Integrable (fun A => (R z A:ℂ)^k) μ) ∧
    (∫ A, f (R z A) ∂μ) = ∫ A, (R z A:ℂ)^k ∂μ := by
  have hh : (fun A => f (R z A)) =ᵐ[μ] fun A => (R z A:ℂ)^k := by
    filter_upwards [nonzero z] with A ha
    exact he _ (lt_of_le_of_ne (sq_nonneg _) ha.symm)
  exact ⟨integrable_congr hh,integral_congr_ae hh⟩

end Cue.HaarZeros
