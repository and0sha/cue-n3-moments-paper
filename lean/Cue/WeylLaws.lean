import Cue.WeylPolynomial
import Mathlib.Probability.Moments.ComplexMGF

/-! # Equality in law from trace-determinant moments

Compact carriers give entire moment generating functions. Equality
of all derivatives at zero gives equality of these functions and hence
of pushforward measures. No nonintegrable observable is approximated
by polynomials. -/
noncomputable section
namespace Cue.WeylLaws
open Complex Filter Set MeasureTheory ProbabilityTheory WeylModel WeylPolynomial
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

variable {m : Model X} {m' : Model Y} {u : X → ℝ} {v : Y → ℝ}

theorem domain (m : Model X) (hu : Continuous u) (z : ℂ) :
    z.re ∈ interior (integrableExpSet u m.μ) := by
  have he : integrableExpSet u m.μ = univ :=
    Set.eq_univ_of_forall fun t => m.integrable (Real.continuous_exp.comp (continuous_const.mul hu))
  rw [he,interior_univ]
  exact mem_univ _

theorem entire (m : Model X) (hu : Continuous u) :
    AnalyticOnNhd ℂ (complexMGF u m.μ) univ :=
  fun z _ => analyticOnNhd_complexMGF _ (domain m hu z)

theorem jets (m : Model X) (hu : Continuous u) (n : ℕ) :
    iteratedDeriv n (complexMGF u m.μ) 0 = ∫ t, (u t:ℂ)^n ∂m.μ := by
  rw [iteratedDeriv_complexMGF (domain m hu 0)]
  simp

theorem law (hu : Continuous u) (hv : Continuous v)
    (h : ∀ n : ℕ, (∫ t, (u t:ℂ)^n ∂m.μ) = ∫ t, (v t:ℂ)^n ∂m'.μ) :
    m.μ.map u = m'.μ.map v := by
  apply Measure.ext_of_complexMGF_eq hu.measurable.aemeasurable hv.measurable.aemeasurable
  have ha := entire m hu
  have hb := entire m' hv
  have hs := ((ha 0 (mem_univ _)).hasFPowerSeriesAt).sub
    (hb 0 (mem_univ _)).hasFPowerSeriesAt
  have he : (fun n => iteratedDeriv n (complexMGF u m.μ) 0) =
      (fun n => iteratedDeriv n (complexMGF v m'.μ) 0) := by
    funext n
    rw [jets m hu,jets m' hv,h]
  simp_rw [show ∀ n, iteratedDeriv n (complexMGF u m.μ) 0 =
    iteratedDeriv n (complexMGF v m'.μ) 0 from congrFun he,sub_self] at hs
  have he' : complexMGF u m.μ =ᶠ[𝓝 (0:ℂ)] complexMGF v m'.μ :=
    hs.eventually_eq_zero.mono fun _ hx => sub_eq_zero.mp hx
  funext z
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ
    (mem_univ _) he' (mem_univ z)

def score (m : Model X) (z : ℂ) (t : X) :=
  ‖UnitaryPolynomial.slope z (m.tr t) (m.dt t)‖^2

omit [OpensMeasurableSpace X] in
theorem continuous (m : Model X) (z : ℂ) : Continuous (score m z) :=
  ((polynomial z).continuous m).norm.pow _

theorem equal (he : table m = table m') (z : ℂ) :
    m.μ.map (score m z) = m'.μ.map (score m' z) :=
  law (continuous m z) (continuous m' z) (fun n => (powers z n).agree he)

end Cue.WeylLaws
