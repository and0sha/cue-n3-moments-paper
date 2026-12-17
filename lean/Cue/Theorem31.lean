import Cue.DistributionBoth
import Cue.ExteriorDensity
import Cue.InteriorCertificate
import Cue.HaarZeros

/-!
# Theorem 3.1 of the paper

The main declaration is `Cue.Theorem31.complete`. It takes no hypotheses.
The definitions below collect the conclusions so their quantifiers can
be inspected independently. The matrix measure is normalized Haar measure
on U(3). Both distribution coordinate systems use Lebesgue measure.
-/
noncomputable section
namespace Cue.Theorem31
open TopologicalSpace Filter Set Metric MeasureTheory
  DistributionAxis DistributionOrder DistributionGerm DistributionUnique DistributionEquation
  InversionDual InversionMeasure InversionWeight MatrixWeyl HaarClassical
open scoped Topology ContDiff Distributions UnitaryBase

/-- The literal Haar integral and the two distributions represent the same
physical moment. Both parameter expansions converge in the topology of
Mathlib distributions. -/
def PhysicalAt (k : ℂ) :=
  Regular M k ∧ Regular N k ∧ HolomorphicAt (family M) k ∧ HolomorphicAt (family N) k ∧
    ∀ φ : Test,
      (IntegrableOn (fun s => moment k s * φ s) (Ioi 0) ∧
        DistributionOrder.value M k φ = ∫ s in Ioi 0, moment k s * φ s) ∧
      (IntegrableOn (fun u => F k u * φ u) (Ioi 0) ∧
        DistributionOrder.value N k φ = ∫ u in Ioi 0, F k u * φ u)

theorem physical {k : ℂ} (hk : -1 < k.re) : PhysicalAt k := by
  have hs := DistributionPoles.half hk
  obtain ⟨hm,hn⟩ := DistributionBoth.holomorphic hs
  exact ⟨hs,(DistributionBoth.same k).mpr hs,hm,hn,fun φ => ⟨integral_s hk φ,integral_u hk φ⟩⟩

/-- The common order is minimal among all distribution charts. At order
zero the leading term equals the value. At positive order it is nonzero.
Both conclusions and the series convergence are part of `Laurent`. -/
def PrincipalAt (a : ℂ) :=
  ∃ (m : ℕ) (A B : D), Minimal M a m ∧ Minimal N a m ∧ m ≤ 4 ∧
    (m ≠ 0 → SharpPoles.Candidate a ∧ ∃ q : ℚ, q ≤ -1 ∧ a = (q:ℂ)) ∧
    Laurent M a m A ∧ Laurent N a m B ∧
    (∀ φ : Test, B φ = A (T (-L) 2 a φ)) ∧
    (Solves a A ↔ SolvesU a B) ∧ Solves a A ∧ SolvesU a B

/-- Equality on a right half-plane determines both global families as
distribution germs, with a common punctured neighborhood for all tests. -/
def Unique :=
  ∀ Y : ℂ → 𝓓'(axis, ℂ), Weak Y →
    ((∀ z : ℂ, 3 < z.re → ∀ φ : 𝓓(axis, ℝ),
        Y z φ = ∫ s in Ioi 0, moment z s * (φ s:ℂ)) →
      ∀ a, ∀ᶠ z in 𝓝[≠] a, Y z = family M z) ∧
    ((∀ z : ℂ, 3 < z.re → ∀ φ : 𝓓(axis, ℝ),
        Y z φ = ∫ u in Ioi 0, F z u * (φ u:ℂ)) →
      ∀ a, ∀ᶠ z in 𝓝[≠] a, Y z = family N z)

/-- The equation holds with complex Euler derivatives throughout the disk. -/
def Origin :=
  ∃ G : ℂ → ℂ → ℂ,
    (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
      AnalyticAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (k,z)) ∧
    (∀ k : ℂ, -1 < k.re → ∀ s ∈ Ico (0:ℝ) (1/9), Converges k s ∧ G k s = moment k s) ∧
    (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 → OriginEuler.L k (G k) z = 0) ∧
    (∀ k : ℂ, -1 < k.re → ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 (1/9)) →
      (∀ t ∈ Ioo (0:ℝ) (1/9), g t = moment k t) → EqOn g (G k) (ball 0 (1/9)))

/-- The pointwise meromorphic density on (0,1/9) and (1/9,1). -/
def Interior :=
  (∀ s ∈ InteriorJets.V,
    (∀ k : ℂ, -1 < k.re → AnglePhysical.actual k s = moment k s) ∧
      (∀ j, Meromorphic (fun z => AngleJet.jet AnglePhysical.actual j z s)) ∧
      (∀ k, AnglePoles.Nonpole k → ContDiffAt ℝ ∞ (AnglePhysical.actual k) s ∧
        (∀ j, AnalyticAt ℂ (fun z => AngleJet.jet AnglePhysical.actual j z s) k) ∧
        EulerReal.L Gauge.q k (AnglePhysical.actual k) s = 0 ∧
        EulerReal.L Gauge.p k (EulerReal.twist k (AnglePhysical.actual k)) s⁻¹ = 0)) ∧
  ∀ a, InteriorCertificate.Expansion a

structure Statement : Prop where
  haar : UnitaryBase.μ.IsHaarMeasure
  normalized : IsProbabilityMeasure UnitaryBase.μ
  null : ∀ z : ℂ, ∀ᵐ A ∂UnitaryBase.μ, deriv (UnitaryPolynomial.Λ A) z ≠ 0
  weyl : moment = Physical.original
  almost : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ∀ k : ℂ, -1 < k.re →
    Converges k s ∧ AnalyticAt ℂ (fun z => moment z s) k
  physical : ∀ k : ℂ, -1 < k.re → PhysicalAt k
  meromorphic : Weak (family M) ∧ Weak (family N)
  unique : Unique
  around : ∀ a, ∀ᶠ z in 𝓝[≠] a, Regular M z ∧ Regular N z ∧
    Solves z (DistributionOrder.value M z) ∧ SolvesU z (DistributionOrder.value N z)
  same : ∀ k, Regular N k ↔ Regular M k
  regular : ∀ k, Regular M k →
    (∀ φ : Test, DistributionOrder.value N k φ = DistributionOrder.value M k (T (-L) 2 k φ)) ∧
    (Solves k (DistributionOrder.value M k) ↔ SolvesU k (DistributionOrder.value N k)) ∧
    Solves k (DistributionOrder.value M k) ∧ SolvesU k (DistributionOrder.value N k)
  principal : ∀ a, PrincipalAt a
  exterior : ∀ (k : ℂ) (s : ℝ), 1 < s → Equations k s
  outerDensity : ∀ (φ : Test), tsupport φ ⊆ Ioi 1 → ∀ a, Regular M a →
    DistributionOrder.value M a φ = ∫ s, moment a s * φ s
  interior : ∀ (k : ℂ) (s : ℝ), 0 < s → s < 1 → s ≠ 1/9 → -1 < k.re → Equations k s
  smooth : ∀ (k : ℂ) (s : ℝ), AnglePhysical.inside s → -1 < k.re →
    ContDiffAt ℝ ∞ (moment k) s ∧ ∀ j, AnalyticAt ℂ (fun z => iteratedDeriv j (moment z) s) k
  innerDensity : Interior
  walls : ∀ (k : ℂ) (s : ℝ), 0 < s → (3 < k.re ∨ ∃ n : ℕ, k = (n:ℂ)) → Equations k s
  origin : Origin

/-- All clauses, for the actual matrix moment, without auxiliary hypotheses. -/
theorem complete : Statement where
  haar := inferInstance
  normalized := inferInstance
  null := HaarZeros.derivative
  weyl := MatrixWeyl.identity
  almost := HaarClassical.almost
  physical := fun _ hk => physical hk
  meromorphic := DistributionBoth.weak
  unique := fun _ h => ⟨DistributionBoth.unique h, DistributionBoth.unique_u h⟩
  around := DistributionBoth.around
  same := DistributionBoth.same
  regular := fun _ h => DistributionBoth.both h
  principal := DistributionBoth.global
  exterior := fun k _ => HaarClassical.exterior k
  outerDensity := fun _ h _ => ExteriorDensity.value h
  interior := fun _ _ => HaarClassical.interior
  smooth := fun _ _ => HaarClassical.smooth
  innerDensity := ⟨InteriorCertificate.continuation,InteriorCertificate.expansion⟩
  walls := fun _ _ => HaarClassical.walls
  origin := HaarClassical.germ

end Cue.Theorem31
