import Cue.DistributionAxis
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compact smooth tests detect nonzero smooth densities -/
noncomputable section
namespace Cue.SmoothTesting
open Complex Filter Set MeasureTheory DistributionAxis
open scoped Topology ContDiff ComplexConjugate

variable {S : Set ℝ} {f : ℝ → ℂ} {x : ℝ}

theorem detect (ho : IsOpen S) (hp : S ⊆ axis) (hf : ContDiffOn ℝ ∞ f S)
    (hx : x ∈ S) (hn : f x ≠ 0) :
    ∃ φ : Test, tsupport φ ⊆ S ∧ (∫ s, f s * φ s) ≠ 0 := by
  obtain ⟨g,hg,hc,hd,hr,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  let b (t : ℝ) := (g t:ℂ)
  have hs : tsupport b ⊆ tsupport g := by
    intro t
    contrapose
    simp only [notMem_tsupport_iff_eventuallyEq]
    intro ht
    filter_upwards [ht] with u hu
    simp only [b,show g u = 0 from hu,ofReal_zero,Pi.zero_apply]
  let ψ (s : ℝ) := conj (f s) * b s
  have hsub : tsupport ψ ⊆ tsupport g := tsupport_mul_subset_right.trans hs
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ S
    · exact (conjCLE.contDiff.contDiffAt.comp t (hf.contDiffAt (ho.mem_nhds ht))).mul
        (ofRealCLM.contDiff.comp hd).contDiffAt
    have hz : t ∉ tsupport ψ := fun h => ht (hg (hsub h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  let φ : Test := ⟨ψ,hψ,IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hsub,
    (hsub.trans hg).trans hp⟩
  refine ⟨φ,hsub.trans hg,?_⟩
  let H (t : ℝ) := f t * φ t
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t ∈ S
    · exact (hf.contDiffAt (ho.mem_nhds ht)).continuousAt.mul hψ.continuous.continuousAt
    have hz : t ∉ tsupport H :=
      fun h => ht (hg (hsub (tsupport_mul_subset_right h)))
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hz).symm
  have hi : Integrable H := hH.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _)
      tsupport_mul_subset_right)
  have hr' (s : ℝ) : (H s).re = ‖f s‖^2 * g s := by
    change (f s * (conj (f s) * (g s:ℂ))).re = _
    rw [← mul_assoc,mul_conj,← ofReal_mul,ofReal_re,Complex.sq_norm]
  have hpos : 0 < ∫ s, (H s).re := by
    apply integral_pos_of_integrable_nonneg_nonzero (f := fun t => (H t).re) (x := x)
      (Complex.continuous_re.comp hH) hi.re
    · intro s
      change 0 ≤ (H s).re
      rw [hr']
      exact mul_nonneg (sq_nonneg _) (hr (mem_range_self s)).1
    · rw [hr',he,mul_one]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have hp' : 0 < (∫ s, H s).re := lt_of_lt_of_eq hpos (integral_re hi)
  intro h
  change (∫ s, H s) = 0 at h
  rw [h,zero_re] at hp'
  exact (lt_irrefl 0) hp'

end Cue.SmoothTesting
