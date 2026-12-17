import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Cue.HalfLine

/-! # From finite-order estimates to Mathlib's distribution spaces

Work first with complex test functions and complex-linear maps. The
restriction to real tests is a Mathlib complex-valued distribution. -/
noncomputable section
namespace Cue.DistributionTests
open TopologicalSpace Filter Set
open scoped ContDiff Distributions Topology CompactConvergenceCLM

abbrev Tests (Ω : Opens ℝ) := 𝓓(Ω, ℂ)
abbrev Dual (Ω : Opens ℝ) := Tests Ω →L[ℂ] ℂ

def JetBound (φ : ℝ → ℂ) (N : ℕ) (M : ℝ) :=
  ∀ j ≤ N, ∀ s : ℝ, ‖iteratedDeriv j φ s‖ ≤ M

variable {Ω : Opens ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def Bound (F : Tests Ω → V) :=
  ∀ (K : Compacts ℝ), (K : Set ℝ) ⊆ Ω → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ φ : Tests Ω, tsupport φ ⊆ K → ∀ M, 0 ≤ M → JetBound φ N M → ‖F φ‖ ≤ C*M

def semin (K : Compacts ℝ) (N : ℕ) (φ : 𝓓_{K}(ℝ, ℂ)) :=
  ∑ j ∈ Finset.range (N+1), ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K j φ

variable {K : Compacts ℝ}

theorem nonneg (φ : 𝓓_{K}(ℝ, ℂ)) (N : ℕ) : 0 ≤ semin K N φ :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

theorem jet (φ : 𝓓_{K}(ℝ, ℂ)) (N : ℕ) : JetBound φ N (semin K N φ) := by
  intro j hj s
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ).trans
    (Finset.single_le_sum (f := fun i => ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K i φ)
      (fun _ _ => apply_nonneg _ _) (by simpa using hj : j ∈ Finset.range (N+1)))

theorem continuous (K : Compacts ℝ) (N : ℕ) : Continuous (semin K N) := by
  apply continuous_finset_sum
  intro j _
  exact (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K).continuous_seminorm j

theorem linear_cont (F : Tests Ω →ₗ[ℂ] V) (hb : Bound F) : Continuous F := by
  apply (TestFunction.continuous_iff_continuous_comp F).mpr
  intro K hK
  obtain ⟨N,C,hC,h⟩ := hb K hK
  let L := F.comp (TestFunction.ofSupportedInCLM (F := ℂ) (n := ⊤) ℂ hK).toLinearMap
  have he (φ : 𝓓_{K}(ℝ, ℂ)) : ‖L φ‖ ≤ C * semin K N φ :=
    h (TestFunction.ofSupportedIn hK φ) φ.tsupport_subset _ (nonneg φ N) (jet φ N)
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) he
    (by simpa [semin] using ((continuous K N).tendsto 0).const_mul C)

def lift (F : Tests Ω →ₗ[ℂ] V) (hb : Bound F) : Tests Ω →L[ℂ] V :=
  ⟨F,linear_cont F hb⟩

def complexify : 𝓓(Ω, ℝ) →L[ℝ] Tests Ω :=
  TestFunction.postcompCLM Complex.ofRealCLM

def realTests (F : Dual Ω) : 𝓓'(Ω, ℂ) :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℂ _
    ((F.restrictScalars ℝ).comp complexify)

theorem eval (F : Dual Ω) (φ : 𝓓(Ω, ℝ)) : realTests F φ = F (complexify φ) := rfl

end Cue.DistributionTests
