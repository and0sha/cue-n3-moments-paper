import Cue.IContIdentify

/-! # Global continued expansion of the moving inner kernel

The same coefficient functions work on all regular compact sets. The
constants and the q-neighborhood are uniform for the full rectangle of
auxiliary parameters. Here k is fixed in the integrability half-plane.
-/
noncomputable section
namespace Cue.IContGlobal

open IContSplit IContActual IContExpansion IContDecomp IContDomain InnerFactor
open Set Filter Mellin MeasureTheory
open scoped Topology ContDiff

variable {H : Envelope} {σ : ℝ} {k : ℂ}

theorem global_expansion (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) :
    ∃ G : ℕ → Z → ℂ → ℂ,
      (∀ j b, b ∈ params → Extends (fun w => InnerExpansion.coefficient H σ k w b j) (G j b)) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, IContExpansion.regular w) →
        Uniform K (ac H σ k) G := by
  have hc : ∀ (j : ℕ) (b : Z), ∃ g : ℂ → ℂ, b ∈ params →
      Extends (fun w => InnerExpansion.coefficient H σ k w b j) g := by
    intro j b
    by_cases hb : b ∈ params
    · obtain ⟨g,hg⟩ := IContCoeff.coefficient_ac hH hs hk hb j
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h' => (hb h').elim⟩
  choose G hG using hc
  refine ⟨G,hG,?_⟩
  intro K hK hr N
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id' K)
  obtain ⟨m,hm⟩ := exists_nat_gt B
  have hp : ∀ w ∈ K, 0 < w.re + m := by
    intro w hw
    linarith [Complex.abs_re_le_norm w,neg_le_abs w.re,hB w hw]
  obtain ⟨C,hC,hE⟩ := IContDecomp.uniform hH h hs hk hK hr m hp N
  refine ⟨C,hC,?_⟩
  filter_upwards [hE] with q hq
  intro b hb w hw
  have he : ∀ j, expansion H σ k m j b w = G j b w :=
    fun j => IContIdentify.identify hH h hs hk hb m j (hG j b hb)
      (show w ∈ domain m from ⟨by linarith [hp w hw],hr w hw⟩)
  simpa only [he] using hq b hb w hw

def inner (σ : ℝ) (k : ℂ) := ac (InnerParameters.envelope InnerCutoff.bare (k,1)) σ k

/-- Specialization to the actual moving kernel with the smooth radial
cutoff, without any assumptions on analytic continuations or remainders. -/
theorem moving (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) :
    (∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params,
      Extends (fun w => ∫ z, ConeMajorant.kernel InnerCutoff.cutoff k w σ b.1 b.2 q 1 z
        ∂halfPlane) (inner σ k q b)) ∧
    ∃ G : ℕ → Z → ℂ → ℂ,
      (∀ j b, b ∈ params → Extends (fun w =>
        InnerAnalytic.coeff InnerCutoff.bare σ b j (k,w)) (G j b)) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, IContExpansion.regular w) →
        Uniform K (inner σ k) G := by
  have hH := InnerParameters.smooth_envelope InnerCutoff.smooth_bare (k,1)
  have h : InnerExpansion.Supported (InnerParameters.envelope InnerCutoff.bare (k,1)) :=
    InnerCutoff.support (fun _ => 1) (k,1)
  have he (w : ℂ) : InnerParameters.envelope InnerCutoff.bare (k,w) =
      InnerParameters.envelope InnerCutoff.bare (k,1) := rfl
  constructor
  case right =>
    obtain ⟨G,hG,hU⟩ := global_expansion hH h hs hk
    refine ⟨G,?_,hU⟩
    intro j b hb
    simp only [InnerAnalytic.coeff,he]
    exact hG j b hb
  filter_upwards [actual hH h hs hk] with q hq
  intro b hb
  refine (hq b hb).2.1.congr ?_
  intro w _
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hi := (InnerCutoff.identity σ q (k,w) b z).symm
  rw [he] at hi
  exact hi

end Cue.IContGlobal
