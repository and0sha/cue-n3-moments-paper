import Cue.ResidueParameter
import Cue.ResidueOuter

/-!
# From accumulating samples to (4.5)

Both the Mellin identities (in w) and the physical inputs (in k)
may be confined to sequences of real points. The orders of the
Taylor subtractions and even the sample sets may vary with k.
-/
noncomputable section
namespace Cue.ResidueSequence

open Complex Filter Cone Frobenius Endpoint Connection Mellin ResidueNormalized
open ResidueParameter ResidueWindow ResiduePhysical
open scoped Topology Real

variable {k z A : ℂ} {i : Bool} {χ ψ : ℝ → ℂ} {e : Expansion}
  {left right : ℂ → Expansion}

/-- An accumulating sequence of real samples suffices for each
frequently quantified hypothesis below. -/
theorem real_samples {P : ℂ → Prop} {t : ℕ → ℝ}
    (ht : Tendsto (fun n => (t n : ℂ)) atTop (𝓝[≠] z))
    (h : ∀ n, P (t n)) : ∃ᶠ x in 𝓝[≠] z, P x :=
  ht.frequently (Eventually.of_forall h).frequently

def rawModel (s : Profiles) (k : ℂ) (i : Bool) (w : ℂ) :=
  raw s.unscaled (w - w₄ k) +
    Strip.H (Models.side i) 6 k w * raw s.radial (2*(w-w₃ k)) +
    Strip.H (Models.side i) 1 k w * raw s.pair (w-w₂ k)

private theorem raw_scale (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    raw (fun t => c * f t) z = c * raw f z := by
  unfold raw
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem raw_eq (s : Profiles) (i : Bool) (hk : -1 < k.re)
    {w : ℂ} (hw : 0 < w.re) (ht : w.re < -2*k.re - 1) :
    rawModel s k i w = model s k i w := by
  rw [rawModel,(Models.original i (show (0:ℝ)<6 by norm_num) hk hw ht).2,
    (Models.original i zero_lt_one hk hw ht).2, model,
    Profiles.actual_endpoints _ hk hw]
  simp only [Strip.scaled, raw_scale, Models.continued]
  ring

structure Samples (i : Bool) (k A : ℂ) (χ ψ : ℝ → ℂ) (e : Expansion) where
  cutoff : χ =ᶠ[𝓝 0] (fun _ => 1)
  b : ℝ
  bound : b < (w₄ k).re
  jet : finite b (physical i χ k) k e
  R : ℂ → ℂ
  terms : ∀ p ∈ ResidueAvoid.window k b, ResidueOuter.Local k p R
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2*k.re - 1
  identity : ∃ᶠ w in 𝓝[≠] z, mellin (physical i χ k) w =
    rawModel (profiles k A ψ) k i w + R w

/-- Extend agreement on samples to a genuine open patch. No
regularity of the chosen point values of R is necessary. -/
theorem Samples.extend (h : Samples i k A χ ψ e) (hk : -1 < k.re) :
    Nonempty (Data i k A χ ψ e) := by
  let s := profiles k A ψ
  let f := transform e (physical i χ k) k
  let g := fun w => model s k i w + h.R w
  have hb := h.bound
  have hz := ResidueAvoid.strip hk (faces_mem hk hb).1 h.lower h.upper
  have hf : MeromorphicAt f h.z := ResidueWindow.meromorphic h.jet _ hz.1
  have ht := ResidueOuter.assemble h.terms
  have hj : Meromorphic (fun w => Models.J i w k) := by
    cases i
    · exact (split_meromorphic k).1
    · exact (split_meromorphic k).2
  have hg : MeromorphicAt g h.z :=
    ((Strip.scaled k s).model_meromorphic k hj h.z).add (ht.meromorphic _ hz)
  have hstrip : ∀ᶠ w in 𝓝 h.z, 0 < w.re ∧ w.re < -2*k.re - 1 :=
    Eventually.and ((isOpen_lt continuous_const continuous_re).mem_nhds h.lower)
      ((isOpen_lt continuous_re continuous_const).mem_nhds h.upper)
  have he : ∀ᶠ w in 𝓝[≠] h.z, f w - g w = 0 := by
    refine (hf.sub hg).eventually_eq_zero_or_eventually_ne_zero.resolve_right ?_
    intro hn
    obtain ⟨w, hw, hn', hw₀, hw₁⟩ :=
      (h.identity.and_eventually (hn.and (hstrip.filter_mono nhdsWithin_le_nhds))).exists
    apply hn'
    change f w - g w = 0
    rw [sub_eq_zero, show f w = mellin (physical i χ k) w from
      (original h.jet hk hb hw₀).2.symm, hw, raw_eq _ _ hk hw₀ hw₁]
  have ho := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  obtain ⟨y, hy, hy', hy₀, hy₁⟩ :=
    (Eventually.and (show ∀ᶠ y in 𝓝[≠] h.z, y ≠ h.z from self_mem_nhdsWithin) ((ho.and hstrip).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨h.b,h.bound,⟨h.cutoff,h.R,ht,y,hy₀,hy₁,?_⟩,h.jet⟩⟩
  filter_upwards [hy',eventually_ne_nhds (show y ≠ h.z from hy),
    (isOpen_lt continuous_const continuous_re).mem_nhds hy₀,
    (isOpen_lt continuous_re continuous_const).mem_nhds hy₁] with w hw hn hw₀ hw₁
  change mellin (physical i χ k) w = rawModel s k i w + h.R w
  rw [(original h.jet hk hb hw₀).2, raw_eq _ _ hk hw₀ hw₁]
  exact sub_eq_zero.mp (hw hn)

/-- An accumulation point of the initial physical data. -/
def Cluster (left right : ℂ → Expansion) (z : ℂ) :=
  z ∈ domain ∧ ∃ᶠ k in 𝓝[≠] z, k ∈ domain ∧
    ∃ (A : ℂ) (χ ψ : ℝ → ℂ), Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      Nonempty (Samples true k A χ ψ (left k)) ∧
      Nonempty (Samples false k A χ ψ (right k))

theorem Cluster.patch (h : Cluster left right z) : Patch left right z := by
  refine ⟨h.1,h.2.mono ?_⟩
  rintro k ⟨hk,a,χ,ψ,hc,hs,⟨l⟩,⟨r⟩⟩
  exact ⟨hk,a,χ,ψ,hc,hs,l.extend hk.1,r.extend hk.1⟩

theorem comparison (hl : Varies left) (hr : Varies right) (h : Cluster left right z)
    (hk : k ∈ domain) :
    (left k).F₄ 0 = (right k).F₄ 0 ∧
    (left k).F₃ 0 = radialValue true k ∧ (right k).F₃ 0 = radialValue false k ∧
    (left k).F₂ 0 = pairValue true k ∧ (right k).F₂ 0 = pairValue false k :=
  ResidueParameter.comparison hl hr h.patch hk

theorem scaled_ratios (hl : Varies left) (hr : Varies right) (h : Cluster left right z)
    (hk : k ∈ domain) :
    (left k).F₄ 0 = (right k).F₄ 0 ∧
    (right k).F₃ 0 ≠ 0 ∧ (right k).F₂ 0 ≠ 0 ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) :=
  ResidueParameter.scaled_ratios hl hr h.patch hk

theorem ratios {y : ℂ} (hl : Varies left) (hr : Varies right) (h : Cluster left right z)
    (hy : y ∈ domain) (he : ∃ᶠ w in 𝓝[≠] y, (right w).F₄ 0 = firstExterior w)
    (hk : k ∈ domain) :
    (left k).F₄ 0 / (right k).F₄ 0 = 1 ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) :=
  ResidueParameter.ratios hl hr h.patch hy he hk

theorem ratios_germ {y : ℂ} (hl : Varies left) (hr : Varies right)
    (h : Cluster left right z) (hy : y ∈ domain) (he : (right y).F₄ 0 ≠ 0)
    (hk : k ∈ domain) :
    (∀ᶠ w in 𝓝[≠] k, (left w).F₄ 0 / (right w).F₄ 0 = 1) ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) :=
  ResidueParameter.ratios_germ hl hr h.patch hy he hk

end Cue.ResidueSequence
