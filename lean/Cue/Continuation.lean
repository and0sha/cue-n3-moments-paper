import Cue.TestFamily
import Cue.Resolved

/-!
# The weak equation at a complex parameter

Starting from scalar pairings with fixed tests, we derive the equation
for the full k-dependent transpose and the homogeneous equation for
a regularized coefficient. The hypothesis concerns the extension of
the original moment, not the extension or vanishing of its residual.
-/

noncomputable section
namespace Cue.Continuation

open TestFamily Lebesgue Filter
open scoped Topology

/-- Only linearity on smooth tests vanishing near the endpoints is used.
At a pole the literal value can, for example, be the zero functional. -/
structure Pairing (l r : ℝ) where
  eval : ℂ → (ℝ → ℂ) → ℂ
  add : ∀ (k : ℂ) {φ ψ}, Test l r φ → Test l r ψ →
    eval k (fun t => φ t + ψ t) = eval k φ + eval k ψ
  scale : ∀ (k c : ℂ) {φ}, Test l r φ →
    eval k (fun t => c * φ t) = c * eval k φ

variable {l r : ℝ} {φ : ℝ → ℂ} {F : ℂ → ℝ → ℂ} {M U : Pairing l r} {a : ℂ}

def Extends (M : Pairing l r) :=
  ∀ φ, Test l r φ → ∀ z : ℂ, 0 < z.re →
    M.eval z φ = ∫ s in l..r, Physical.original z s * φ s

def WeakMeromorphic (M : Pairing l r) :=
  ∀ φ, Test l r φ → Meromorphic (fun z => M.eval z φ)

def WeakAnalytic (M : Pairing l r) (a : ℂ) :=
  ∀ φ, Test l r φ → AnalyticAt ℂ (fun z => M.eval z φ) a

theorem varying_meromorphic (hm : WeakMeromorphic M) (hF : Family l r F) :
    Meromorphic (fun z => M.eval z (F z)) := by
  induction hF with
  | @term g f hg hf =>
    simp only [M.scale _ _ hf]
    exact fun z => (hg.analyticAt z).meromorphicAt.mul (hm f hf z)
  | @add f g hf hg ihf ihg =>
    simp only [M.add _ (hf.test _) (hg.test _)]
    exact fun z => (ihf z).add (ihg z)

theorem varying_analytic (hm : WeakAnalytic M a) (hF : Family l r F) :
    AnalyticAt ℂ (fun z => M.eval z (F z)) a := by
  induction hF with
  | @term g f hg hf =>
    simp only [M.scale _ _ hf]
    exact (hg.analyticAt _).mul (hm f hf)
  | @add f g hf hg ihf ihg =>
    simp only [M.add _ (hf.test _) (hg.test _)]
    exact ihf.add ihg

/-- Regularization on fixed tests also clears a variable test family. -/
theorem varying_clears {m : ℕ} (hu : ∀ f, Test l r f →
    ∀ᶠ z in 𝓝[≠] a, U.eval z f = (z-a)^m * M.eval z f) (hF : Family l r F) :
    ∀ᶠ z in 𝓝[≠] a, U.eval z (F z) = (z-a)^m * M.eval z (F z) := by
  induction hF with
  | @term g f hg hf =>
    filter_upwards [hu f hf] with z hz
    rw [M.scale _ _ hf, U.scale _ _ hf, hz]
    ring
  | @add f g hf hg ihf ihg =>
    filter_upwards [ihf, ihg] with z hz hz'
    rw [M.add _ (hf.test _) (hg.test _), U.add _ (hf.test _) (hg.test _),
      hz,hz',mul_add]

/-- The distributional identity (3.2) on every punctured parameter
neighborhood. The half-plane identity used here is proved in weak_ds. -/
theorem eq32 (hl : 0 < l) (hlr : l ≤ r) (hφ : Test l r φ)
    (hm : WeakMeromorphic M) (he : Extends M) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, M.eval z (transpose z φ) = 0 := by
  have h := transpose_family hφ
  apply Laurent.continueFromHalfPlane (varying_meromorphic hm h) _ a
  intro z hz
  have hz' : 0 < z.re := by linarith
  exact (he _ (h.test z) z hz').trans (weak_ds hl hlr hφ.1 hφ.2.1 hφ.2.2 hz')

theorem regular (hl : 0 < l) (hlr : l ≤ r) (hφ : Test l r φ)
    (hm : WeakMeromorphic M) (he : Extends M) (ha : WeakAnalytic M a) :
    M.eval a (transpose a φ) = 0 := by
  have h := varying_analytic ha (transpose_family hφ)
  exact (h.frequently_zero_iff_eventually_zero.mp
    (eq32 hl hlr hφ hm he a).frequently).self_of_nhds

/-- At a pole of exact order m this is the equation on the leading
Laurent coefficient. For m greater than the order the conclusion
also holds, with the regularized value zero. -/
theorem leading (hl : 0 < l) (hlr : l ≤ r) (hφ : Test l r φ)
    (hm : WeakMeromorphic M) (he : Extends M) (ha : WeakAnalytic U a)
    {m : ℕ} (hu : ∀ f, Test l r f →
      ∀ᶠ z in 𝓝[≠] a, U.eval z f = (z-a)^m * M.eval z f) :
    U.eval a (transpose a φ) = 0 := by
  have hh : ∀ᶠ z in 𝓝[≠] a, U.eval z (transpose z φ) = 0 := by
    filter_upwards [varying_clears hu (transpose_family hφ), eq32 hl hlr hφ hm he a]
      with z hz hz'
    rw [hz,hz',mul_zero]
  exact ((varying_analytic ha (transpose_family hφ)).frequently_zero_iff_eventually_zero.mp
    hh.frequently).self_of_nhds

end Cue.Continuation
