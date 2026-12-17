import Cue.UnitaryLaw
import Cue.WeylMeasure
import Cue.WeylLaws

/-! # Matrix Haar measure and the angular integral used by the certificates

The result is an equality of laws for every complex evaluation point
of the derivative. It implies equivalence of absolute convergence and
equality of the complex moments. The measure on the left is normalized
Haar measure on the matrix group, constructed in UnitaryBase. -/
noncomputable section
namespace Cue.MatrixWeyl
open Complex MeasureTheory WeylModel UnitaryBase WeylCoordinates WeylLaws
open ZeroLocus (Angles)
open Torus (cube)
open scoped ComplexConjugate

def R (z : ℂ) (A : U) : ℝ := ‖deriv (UnitaryPolynomial.Λ A) z‖^2
def S (z : ℂ) (a : Angles) : ℝ := ‖deriv (Physical.Λ a) z‖^2

theorem matrix (z : ℂ) : R z = score UnitaryBase.data z := by
  funext A
  rw [R,(UnitaryPolynomial.derivative A z).deriv]
  rfl

theorem angles (z : ℂ) : S z = score WeylMeasure.data z := by
  funext a
  rw [S,(Physical.lambda_deriv a z).deriv]
  change ‖-conj (D (0,a))*(3*z^2 - 2*z*T (0,a) + E (0,a))‖^2 =
    ‖UnitaryPolynomial.slope z (T (0,a)) (D (0,a))‖^2
  rw [← second,UnitaryPolynomial.slope]
  congr 2
  linear_combination -conj (T (0,a)) * normD (0,a)

theorem joint_table : table UnitaryBase.data = table WeylMeasure.data :=
  WeylWords.unique UnitaryLaw.relations WeylMeasure.relations

theorem law (z : ℂ) : μ.map (R z) = WeylMeasure.ν.map (S z) := by
  rw [matrix,angles]
  exact equal joint_table z

theorem cr (z : ℂ) : Continuous (R z) :=
  (matrix z).symm ▸ WeylLaws.continuous UnitaryBase.data z

theorem cs (z : ℂ) : Continuous (S z) :=
  (angles z).symm ▸ WeylLaws.continuous WeylMeasure.data z

theorem integrable_iff (z : ℂ) {f : ℝ → ℂ} (hf : Measurable f) :
    Integrable (fun A => f (R z A)) μ ↔
      IntegrableOn (fun a => f (S z a) * AngleCubic.mass (0,a)) cube := by
  have hr := integrable_map_measure (μ := μ) hf.aestronglyMeasurable (cr z).measurable.aemeasurable
  have hs := integrable_map_measure (μ := WeylMeasure.ν) hf.aestronglyMeasurable
    (cs z).measurable.aemeasurable
  rw [law] at hr
  exact hr.symm.trans (hs.trans (WeylMeasure.integrable _))

theorem integration (z : ℂ) {f : ℝ → ℂ} (hf : Measurable f) :
    (∫ A, f (R z A) ∂μ) = (6 * (2 * (Real.pi : ℂ))^3)⁻¹ *
      ∫ a in cube, f (S z a) * AngleCubic.mass (0,a) := by
  rw [← integral_map (cr z).measurable.aemeasurable hf.aestronglyMeasurable,law,
    integral_map (cs z).measurable.aemeasurable hf.aestronglyMeasurable,WeylMeasure.integral,
    WeylMeasure.factor]
  rfl

/-- Relate the exponent in the paper to the squared derivative used
for the comparison of laws. This includes a zero derivative. -/
theorem norm_power (k : ℂ) (z : ℂ) :
    (‖z‖ : ℂ)^(2*k) = ((‖z‖^2 : ℝ):ℂ)^k := by
  simpa only [ofReal_ofNat,Real.rpow_two] using cpow_mul_ofReal_nonneg (norm_nonneg z) 2 k

/-- The literal matrix Haar moment of the paper. -/
def moment (k : ℂ) (s : ℝ) : ℂ :=
  ∫ A, (‖deriv (UnitaryPolynomial.Λ A) (Real.sqrt s:ℂ)‖:ℂ)^(2*k) ∂μ

def Converges (k : ℂ) (s : ℝ) :=
  Integrable (fun A => (‖deriv (UnitaryPolynomial.Λ A) (Real.sqrt s:ℂ)‖:ℂ)^(2*k)) μ

theorem convergence (k : ℂ) (s : ℝ) : Converges k s ↔
    IntegrableOn (fun a => (S (Real.sqrt s) a:ℂ)^k * AngleCubic.mass (0,a)) cube := by
  unfold Converges
  simp_rw [norm_power]
  exact integrable_iff (f := fun t : ℝ => (t:ℂ)^k) (Real.sqrt s)
    (Complex.measurable_ofReal.pow measurable_const)

theorem value (k : ℂ) (s : ℝ) : moment k s = Physical.original k s := by
  unfold moment
  simp_rw [norm_power]
  exact integration (f := fun t : ℝ => (t:ℂ)^k) (Real.sqrt s)
    (Complex.measurable_ofReal.pow measurable_const)

theorem identity : moment = Physical.original := funext fun k => funext (value k)

end Cue.MatrixWeyl
