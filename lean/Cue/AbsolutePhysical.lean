import Cue.ExteriorCancellation
import Cue.ExteriorRemovable
import Cue.AbsoluteJoined

/-! # Absolute coefficients characterized solely by the exterior Weyl moment

The definition below only uses the integral, its cutoff and a leading
indicial root. Uniqueness holds for every meromorphic continuation from
a right half-plane. The shifted integral realizes that unique value.
At a resonance we take a germ in the parameter. -/
noncomputable section
namespace Cue.AbsolutePhysical
open Filter Set MeasureTheory Cone EdgeFactors Endpoint Connection ResiduePhysical
open WeylCutoff CompleteAbsolute ExteriorMellin ExteriorStrip PrincipalFinal
open scoped Topology

variable {k a : ℂ} {f : Face}

def IsCoefficient (f : Face) (k a : ℂ) : Prop :=
  ∃ (F : ℂ → ℂ) (b : ℝ), Meromorphic F ∧
    (∀ w : ℂ, b < w.re → HasMellin (physical false χ k) w (F w)) ∧
    HasResidue F (root f k) a

theorem unique {d : ℂ} (h : IsCoefficient f k a) (h' : IsCoefficient f k d) : a = d := by
  obtain ⟨F,b,hf,he,hr⟩ := h
  obtain ⟨G,c,hg,he',hr'⟩ := h'
  let z : ℂ := ↑(max b c + 1)
  have hz : max b c < z.re := by simp only [z,Complex.ofReal_re];linarith
  have hu : F =ᶠ[𝓝 z] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    have hm := max_lt_iff.mp (show max b c < w.re from hw)
    exact (he w hm.1).2.symm.trans (he' w hm.2).2
  have heq := ResidueWindow.continue_on isPreconnected_univ
    hf.meromorphicOn hg.meromorphicOn (mem_univ z) hu (mem_univ (root f k))
  exact (congr_residue hr heq).unique hr'

theorem characterize (hk : Nonresonant k) :
    IsCoefficient f k a ↔ a = exterior f k := by
  obtain ⟨F,hm,he,h₄,h₃,h₂⟩ := ExteriorFinal.mellin hk
  have h : IsCoefficient f k (exterior f k) := by
    refine ⟨F,edge k,hm,he,?_⟩
    cases f
    · exact h₄
    · exact h₃
    · exact h₂
  exact ⟨fun ha => unique ha h,fun ha => ha.symm ▸ h⟩

theorem integral_formula (hk : Nonresonant k) {n : ℕ} (hn : bound k < n) (f : Face) :
    IntegrableOn (density false f n k) (EdgeWeak.I false) ∧
    integral false f n k ≠ 0 ∧ tailProd f n k (root f k) ≠ 0 ∧
    IsCoefficient f k (integral false f n k / tailProd f n k (root f k)) := by
  have hd := nonzero_of_nonresonant f n hk
  obtain ⟨hi,he⟩ := ExteriorTransfer.integrals hk hn f
  refine ⟨hi,?_,hd,(characterize hk).mpr (ExteriorTransfer.answer_eq hk hn f)⟩
  rw [he]
  exact mul_ne_zero hd (CompleteAbsolute.nonzero hk f)

theorem continuation (f : Face) (k : ℂ) :
    MeromorphicAt (exterior f) k ∧
    (∀ᶠ z in 𝓝[≠] k, ∀ a, IsCoefficient f z a ↔ a = exterior f z) ∧
    -1 ≤ (ExteriorOrders.term f k).order ∧
    meromorphicOrderAt (exterior f) k = ((ExteriorOrders.term f k).order : WithTop ℤ) ∧
    (ExteriorOrders.term f k).coeff ≠ 0 ∧
    Tendsto (fun z => exterior f z / (z-k)^(ExteriorOrders.term f k).order)
      (𝓝[≠] k) (𝓝 (ExteriorOrders.term f k).coeff) :=
  ⟨ExteriorContinuation.meromorphic f k,
    (ExteriorContinuation.nearby k).mono fun _ hz _ => characterize hz,
    ExteriorSimple.simple f k,ExteriorLimits.order f k,ExteriorLimits.limit f k⟩

end Cue.AbsolutePhysical
