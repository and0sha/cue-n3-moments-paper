import Cue.Distribution

/-!
# Compatibility of Weyl distributions on the positive half-line

Use any finite positive interval enclosing the support in its interior.
Both the meromorphic germ and the holomorphic numerator after a fixed
number of shifts are independent of that choice.
-/

noncomputable section
namespace Cue.HalfLine

open Filter Set MeasureTheory TestFamily Bernstein Distribution
open scoped Topology ContDiff

variable {l r c d : ℝ} {φ : ℝ → ℂ}

theorem enclose (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ Ioi 0) :
    ∃ l r : ℝ, 0 < l ∧ l ≤ r ∧ tsupport φ ⊆ Ioo l r := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (show IsCompact (tsupport φ) from hc).exists_isMinOn hn
      (continuousOn_id)
    obtain ⟨y,hy,hmax⟩ := (show IsCompact (tsupport φ) from hc).exists_isMaxOn hn
      (continuousOn_id)
    have hpos : 0 < x := hp hx
    have hxy : x ≤ y := hmin hy
    refine ⟨x/2, y+1, by linarith, by linarith, ?_⟩
    intro z hz
    have h₁ : x ≤ z := hmin hz
    have h₂ : z ≤ y := hmax hz
    exact ⟨by linarith, by linarith⟩
  · exact ⟨1,2,by norm_num,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem test (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo l r) : Test l r φ :=
  ⟨hf, notMem_tsupport_iff_eventuallyEq.mp (fun h => (lt_irrefl l) (hs h).1),
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (lt_irrefl r) (hs h).2)⟩

def integral (φ : ℝ → ℂ) (k : ℂ) := ∫ s : ℝ, Physical.original k s * φ s

theorem agreement (hl : 0 < l) (hlr : l ≤ r) (hf : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo l r) {k : ℂ} (hk : 0 < k.re) :
    (family hl hlr).eval k φ = integral φ k := by
  rw [extends_weyl hl hlr φ (test hf hs) k hk, intervalIntegral.integral_of_le hlr]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hh : x ∉ tsupport φ := fun h => hx ⟨(hs h).1,(hs h).2.le⟩
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hh)

theorem unique (hl : 0 < l) (hlr : l ≤ r) (hf : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo l r) {M : ℂ → ℂ} (hm : Meromorphic M)
    (he : ∀ z : ℂ, 0 < z.re → M z = integral φ z) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, M z = (family hl hlr).eval z φ := by
  have hz : ∀ z : ℂ, 3 < z.re → M z - (family hl hlr).eval z φ = 0 := by
    intro z h
    rw [he z (by linarith), agreement hl hlr hf hs (by linarith),sub_self]
  exact (Laurent.continueFromHalfPlane (f := fun z => M z - (family hl hlr).eval z φ)
    (fun z => (hm z).sub (meromorphic hl hlr φ (test hf hs) z)) hz a).mono
    fun _ h => sub_eq_zero.mp h

theorem compatible (hl : 0 < l) (hlr : l ≤ r) (hc : 0 < c) (hcd : c ≤ d)
    (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo l r) (ht : tsupport φ ⊆ Ioo c d)
    (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, (family hl hlr).eval z φ = (family hc hcd).eval z φ :=
  unique hc hcd hf ht (meromorphic hl hlr _ (test hf hs))
    (fun _ h => agreement hl hlr hf hs h) a

theorem numerator_eq (hl : 0 < l) (hlr : l ≤ r) (hc : 0 < c) (hcd : c ≤ d)
    (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo l r) (ht : tsupport φ ⊆ Ioo c d)
    (n : ℕ) (a : ℂ) (ha : 0 < a.re + n) :
    numerator l r n φ a = numerator c d n φ a := by
  have hu := test hf hs
  have hv := test hf ht
  have h : ∀ᶠ z in 𝓝[≠] a, numerator l r n φ z - numerator c d n φ z = 0 := by
    filter_upwards [clearing hl hlr ha, clearing hc hcd ha,
      compatible hl hlr hc hcd hf hs ht a] with z hz hw he
    rw [← hz.2 φ hu, ← hw.2 φ hv, he, sub_self]
  have he := (numerator_analytic hl hlr hu ha).sub (numerator_analytic hc hcd hv ha)
  exact sub_eq_zero.mp (he.frequently_zero_iff_eventually_zero.mp h.frequently).self_of_nhds

theorem continuation (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hp : tsupport φ ⊆ Ioi 0) :
    ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 0 < z.re → M z = integral φ z) ∧
      ∀ l r : ℝ, ∀ (hl : 0 < l) (hlr : l ≤ r), tsupport φ ⊆ Ioo l r →
        ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, M z = (family hl hlr).eval z φ := by
  obtain ⟨l,r,hl,hlr,hs⟩ := enclose hc hp
  exact ⟨fun z => (family hl hlr).eval z φ, meromorphic hl hlr φ (test hf hs),
    fun _ h => agreement hl hlr hf hs h, fun _ _ hc hcd ht =>
      compatible hl hlr hc hcd hf hs ht⟩

end Cue.HalfLine
