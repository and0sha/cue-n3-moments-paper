import Cue.EdgeCharts
import Cue.FirstNonzero

/-!
# Connection ratios of the actual Mellin residues

No initial asymptotic expansions or hypotheses on dependence of
coefficients on k enter these statements. The remaining input concerns
the discrepancy of the two explicit chart integrals for sample
parameters. The quotient on the unscaled face is a punctured germ.
-/
noncomputable section
namespace Cue.EdgeRatios
open Complex Filter Cone Connection Mellin ResidueNormalized ResidueParameter
open EdgeResidue EdgeCharts
open scoped Topology Real

variable {k z : ℂ}

/-- Sample parameters may use independent radial and angular cutoffs.
Only bounds at the three leading points are required. -/
def Samples (z : ℂ) :=
  z ∈ domain ∧ ∃ᶠ k in 𝓝[≠] z, k ∈ domain ∧
    ∃ (δ r h : ℝ) (A : ℂ), 0 < r ∧ AtFaces δ r h k A

theorem comparison (h : Samples z)
    (hk : k ∈ domain) :
    amplitude true .triple k = amplitude false .triple k ∧
    amplitude true .radial k = radialValue true k ∧ amplitude false .radial k = radialValue false k ∧
    amplitude true .pair k = pairValue true k ∧ amplitude false .pair k = pairValue false k := by
  have hz := h.1
  have he : ∃ᶠ x in 𝓝[≠] z,
      amplitude true .triple x = amplitude false .triple x ∧
      amplitude true .radial x = radialValue true x ∧ amplitude false .radial x = radialValue false x ∧
      amplitude true .pair x = pairValue true x ∧ amplitude false .pair x = pairValue false x := by
    refine h.2.mono ?_
    intro x hx
    obtain ⟨hd,_,_,_,_,hr,ht⟩ := hx
    obtain ⟨a₄,a₃,a₂⟩ := identify hr hd ht true
    obtain ⟨b₄,b₃,b₂⟩ := identify hr hd ht false
    exact ⟨a₄.trans b₄.symm,a₃,b₃,a₂,b₂⟩
  exact ⟨(varies true .triple).eqOn_of_preconnected_of_frequently_eq (varies false .triple) connected hz
      (he.mono (fun _ h => h.1)) hk,
    (varies true .radial).eqOn_of_preconnected_of_frequently_eq (radial_analytic true) connected hz
      (he.mono (fun _ h => h.2.1)) hk,
    (varies false .radial).eqOn_of_preconnected_of_frequently_eq (radial_analytic false) connected hz
      (he.mono (fun _ h => h.2.2.1)) hk,
    (varies true .pair).eqOn_of_preconnected_of_frequently_eq (pair_analytic true) connected hz
      (he.mono (fun _ h => h.2.2.2.1)) hk,
    (varies false .pair).eqOn_of_preconnected_of_frequently_eq (pair_analytic false) connected hz
      (he.mono (fun _ h => h.2.2.2.2)) hk⟩

/-- Continuation from any accumulating sequence to all nonresonant k with Re k > -1. -/
theorem scaled_ratios (h : Samples z)
    (hk : k ∈ domain) :
    amplitude true .triple k = amplitude false .triple k ∧
    amplitude false .radial k ≠ 0 ∧ amplitude false .pair k ≠ 0 ∧
    amplitude true .radial k / amplitude false .radial k = 2 * cos (π * k) ∧
    amplitude true .pair k / amplitude false .pair k = -cot (π * k) := by
  obtain ⟨h₄,a,b,c,d⟩ := comparison h hk
  rw [a,b,c,d]
  exact ⟨h₄,gammaRatios hk.2⟩

theorem ratios_germ (h : Samples z)
    (hk : k ∈ domain) :
    (∀ᶠ w in 𝓝[≠] k, amplitude true .triple w / amplitude false .triple w = 1) ∧
    amplitude true .radial k / amplitude false .radial k = 2 * cos (π * k) ∧
    amplitude true .pair k / amplitude false .pair k = -cot (π * k) := by
  have hf : ∃ᶠ x in 𝓝[≠] z, amplitude true .triple x = amplitude false .triple x :=
    h.2.mono fun _ hx => (comparison h hx.1).1
  have h₀ : ∀ᶠ x in 𝓝 z, amplitude true .triple x - amplitude false .triple x = 0 :=
    (((varies true .triple) z h.1).sub ((varies false .triple) z h.1)).frequently_zero_iff_eventually_zero.mp
      (hf.mono fun _ hh => sub_eq_zero.mpr hh)
  have heq := ResidueWindow.continue_on connected
    (F := fun x => amplitude true .triple x) (G := fun x => amplitude false .triple x)
    (fun x hx => ((varies true .triple) x hx).meromorphicAt)
    (fun x hx => ((varies false .triple) x hx).meromorphicAt) h.1
    (h₀.mono fun _ hh => sub_eq_zero.mp hh) hk
  have hne := FirstNonzero.germ hk
  refine ⟨?_,(scaled_ratios h hk).2.2.2⟩
  filter_upwards [heq,hne] with w ha hb
  exact (congrArg (fun x => x / amplitude false .triple w) ha).trans (div_self hb)

end Cue.EdgeRatios
