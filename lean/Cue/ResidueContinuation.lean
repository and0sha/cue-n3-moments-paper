import Cue.ResidueSequence

/-!
# Meromorphic continuation of the ratios as functions of k

Here we construct continuations of the sampled ratios themselves.
This does not require analytic variation of the Frobenius coefficients.
Identification with separately defined coefficients outside the sample
set is a different statement, covered by ResidueSequence.ratios.
-/
noncomputable section
namespace Cue.ResidueContinuation

open Complex Set Filter Cone Frobenius ResidueSequence ResidueNormalized ResidueParameter
open scoped Topology Real

variable {k z : ℂ} {left right : ℂ → Expansion} {S : Set ℂ} {f g : ℂ → ℂ}

/-- The continuation agrees on the sample set. Its germ at each
point of the complex plane, including at a resonance, is uniquely
determined even by agreement on a subset accumulating at z. -/
def Extends (S : Set ℂ) (z : ℂ) (f g : ℂ → ℂ) : Prop :=
  (∃ᶠ k in 𝓝[≠] z, k ∈ S) ∧ Meromorphic g ∧ EqOn f g S ∧
    ∀ h : ℂ → ℂ, Meromorphic h → (∃ᶠ k in 𝓝[≠] z, k ∈ S ∧ h k = f k) →
      ∀ p : ℂ, h =ᶠ[𝓝[≠] p] g

theorem extend (hc : ∃ᶠ k in 𝓝[≠] z, k ∈ S) (hg : Meromorphic g)
    (he : EqOn f g S) : Extends S z f g := by
  refine ⟨hc,hg,he,?_⟩
  intro h hh hs p
  have h₀ : ∀ᶠ k in 𝓝[≠] z, h k - g k = 0 := by
    refine ((hh z).sub (hg z)).eventually_eq_zero_or_eventually_ne_zero.resolve_right ?_
    intro hn
    obtain ⟨k,⟨hk,hk'⟩,hn'⟩ := (hs.and_eventually hn).exists
    exact hn' (sub_eq_zero.mpr (hk'.trans (he hk)))
  have ho := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h₀)
  obtain ⟨y,hy,hopen⟩ := (Eventually.and
    (show ∀ᶠ y in 𝓝[≠] z, y ≠ z from self_mem_nhdsWithin)
    (ho.filter_mono nhdsWithin_le_nhds)).exists
  refine ResidueWindow.continue_on isPreconnected_univ (fun x _ => hh x)
    (fun x _ => hg x) (mem_univ y) ?_ (mem_univ p)
  filter_upwards [hopen,eventually_ne_nhds hy] with x hx hne
  exact sub_eq_zero.mp (hx hne)

theorem cosine : Meromorphic (fun k : ℂ => 2 * cos (π * k)) := by
  have h : Differentiable ℂ (fun k : ℂ => 2 * cos (π * k)) := by fun_prop
  exact fun k => (h.analyticAt k).meromorphicAt

theorem cotangent : Meromorphic (fun k : ℂ => -cot (π * k)) := by
  have h : Differentiable ℂ (fun k : ℂ => cos (π * k)) := by fun_prop
  have h' : Differentiable ℂ (fun k : ℂ => sin (π * k)) := by fun_prop
  simp_rw [cot_eq_cos_div_sin]
  exact fun k => ((h.analyticAt k).meromorphicAt.div (h'.analyticAt k).meromorphicAt).neg

/-- k belongs to the sample set precisely when we have finite
physical data for both signs with common unscaled amplitude. -/
def sample (left right : ℂ → Expansion) : Set ℂ :=
  {k | k ∈ domain ∧ ∃ (A : ℂ) (χ ψ : ℝ → ℂ), Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
    Nonempty (Samples true k A χ ψ (left k)) ∧
    Nonempty (Samples false k A χ ψ (right k))}

theorem pointwise (hk : k ∈ sample left right) :
    (left k).F₄ 0 = (right k).F₄ 0 ∧
    (right k).F₃ 0 ≠ 0 ∧ (right k).F₂ 0 ≠ 0 ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) := by
  obtain ⟨hd,_,_,_,hc,hs,⟨l⟩,⟨r⟩⟩ := hk
  exact ResidueNormalized.comparison hd.1 hd.2 hc hs (l.extend hd.1).some (r.extend hd.1).some

/-- The two scaled ratios have unique continuations without any
nonvanishing hypothesis. The accumulation point may be resonant. -/
theorem scaled (hc : ∃ᶠ k in 𝓝[≠] z, k ∈ sample left right) :
    Extends (sample left right) z
      (fun k => (left k).F₃ 0 / (right k).F₃ 0) (fun k => 2 * cos (π * k)) ∧
    Extends (sample left right) z
      (fun k => (left k).F₂ 0 / (right k).F₂ 0) (fun k => -cot (π * k)) :=
  ⟨extend hc cosine (fun _ hk => (pointwise hk).2.2.2.1),
   extend hc cotangent (fun _ hk => (pointwise hk).2.2.2.2)⟩

/-- Only samples on which the first ratio is defined are used here.
The explicit exterior formula is unnecessary for this continuation. -/
theorem first (hc : ∃ᶠ k in 𝓝[≠] z, k ∈ sample left right ∧ (right k).F₄ 0 ≠ 0) :
    Extends {k | k ∈ sample left right ∧ (right k).F₄ 0 ≠ 0} z
      (fun k => (left k).F₄ 0 / (right k).F₄ 0) (fun _ => 1) := by
  refine extend hc (Meromorphic.const 1) ?_
  intro k hk
  change (left k).F₄ 0 / (right k).F₄ 0 = 1
  rw [(pointwise hk.1).1,div_self hk.2]

open Endpoint ResiduePhysical Connection Mellin

variable {A : ℂ} {χ ψ : ℝ → ℂ} {i : Bool} {b : ℝ}

/-- A continuation of the physical integral in w, with its three
residues. There is no Frobenius or endpoint estimate in this definition. -/
def Physical (i : Bool) (χ : ℝ → ℂ) (k : ℂ) (b : ℝ) (z : ℂ)
    (G : ℂ → ℂ) (a₄ a₃ a₂ : ℂ) :=
  MeromorphicOn G (ResidueAvoid.window k b) ∧
    (∀ᶠ w in 𝓝 z, HasMellin (physical i χ k) w (G w)) ∧
    HasResidue G (w₄ k) a₄ ∧ HasResidue G (w₃ k) a₃ ∧ HasResidue G (w₂ k) a₂

theorem direct (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re) (h : Charts (profiles k A ψ) k i χ b)
    (hi : ∀ᶠ w in 𝓝 h.z, MellinConvergent (physical i χ k) w) :
    ∃ G, Physical i χ k b h.z G A (radialValue i k) (pairValue i k) ∧
      ∀ F : ℂ → ℂ, MeromorphicOn F (ResidueAvoid.window k b) →
        mellin (physical i χ k) =ᶠ[𝓝 h.z] F →
        ∀ p ∈ ResidueAvoid.window k b, G =ᶠ[𝓝[≠] p] F := by
  obtain ⟨G,hm,ho,⟨h₄,h₃,h₂⟩,hu⟩ := physical_residues h hk.1 hb hk.2 hi
  refine ⟨G,⟨hm,ho,h₄,?_,?_⟩,hu⟩
  · rw [radialValue,← Models.radial_eq]
    convert h₃ using 1
    simp only [Strip.scaled,profiles,Models.radial,Models.continued]
    ring
  · rw [pairValue,← Models.pair_eq i hk.1 hc hs]
    convert h₂ using 1
    simp only [Strip.scaled,profiles,Models.pair,Models.continued]
    ring

/-- The comparison of physical Mellin residues does not need an
asymptotic expansion of the CUE moment on either side. -/
theorem direct_ratios (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re)
    (l : Charts (profiles k A ψ) k true χ b) (r : Charts (profiles k A ψ) k false χ b)
    (hl : ∀ᶠ w in 𝓝 l.z, MellinConvergent (physical true χ k) w)
    (hr : ∀ᶠ w in 𝓝 r.z, MellinConvergent (physical false χ k) w) :
    ∃ G H a c d e,
      Physical true χ k b l.z G A a c ∧ Physical false χ k b r.z H A d e ∧
      d ≠ 0 ∧ e ≠ 0 ∧ a / d = 2 * cos (π * k) ∧ c / e = -cot (π * k) := by
  obtain ⟨G,hG,_⟩ := direct hk hc hs hb l hl
  obtain ⟨H,hH,_⟩ := direct hk hc hs hb r hr
  exact ⟨G,H,_,_,_,_,hG,hH,gammaRatios hk.2⟩

end Cue.ResidueContinuation
