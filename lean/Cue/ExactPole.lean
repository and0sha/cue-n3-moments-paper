import Cue.Continuation

/-!
# Removing superfluous common powers

If every regularized pairing vanishes at the center, divide each by one
more power using the analytic divided difference. This preserves linearity
on tests even at the center. A least common clearing exponent thus yields
a nonzero pairing whenever it is positive.
-/

noncomputable section
namespace Cue.ExactPole

open Filter Continuation TestFamily
open scoped Topology

variable {l r : ℝ} {U : Pairing l r} {a : ℂ} {φ : ℝ → ℂ}

private def quotient (U : Pairing l r) (a : ℂ) (φ : ℝ → ℂ) :=
  dslope (fun z => U.eval z φ) a

private theorem scaled (U : Pairing l r) (a z : ℂ) (φ : ℝ → ℂ) :
    (z-a) * quotient U a φ z = U.eval z φ - U.eval a φ :=
  sub_smul_dslope (fun t => U.eval t φ) a z

private theorem analytic (ha : WeakAnalytic U a) (hφ : Test l r φ) :
    AnalyticAt ℂ (quotient U a φ) a := by
  obtain ⟨p,hp⟩ := ha φ hφ
  exact hp.has_fpower_series_dslope_fslope.analyticAt

private theorem cancel {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ z : ℂ, (z-a)*f z = (z-a)*g z) (w : ℂ) : f w = g w := by
  have he (z : ℂ) (hz : z ≠ a) : f z = g z := mul_left_cancel₀ (sub_ne_zero.mpr hz) (h z)
  by_cases hw : w = a
  · subst w
    apply (hf.frequently_eq_iff_eventually_eq hg).mp _ |>.self_of_nhds
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact he z hz
  exact he w hw

private def lower (ha : WeakAnalytic U a) : Pairing l r where
  eval z φ := quotient U a φ z
  add := by
    intro w φ ψ hφ hψ
    have hv : Test l r (fun t => φ t + ψ t) := ⟨hφ.1.add hψ.1,
      by simpa using hφ.2.1.add hψ.2.1, by simpa using hφ.2.2.add hψ.2.2⟩
    refine cancel (analytic ha hv) ((analytic ha hφ).add (analytic ha hψ)) ?_ w
    intro z
    simp only [Pi.add_apply]
    rw [mul_add, scaled, scaled, scaled, U.add z hφ hψ, U.add a hφ hψ]
    ring
  scale := by
    intro w c φ hφ
    have hv : Test l r (fun t => c * φ t) := ⟨contDiff_const.mul hφ.1,
      WeakParts.vanish_product hφ.2.1 _, WeakParts.vanish_product hφ.2.2 _⟩
    refine cancel (analytic ha hv) (analyticAt_const.mul (analytic ha hφ)) ?_ w
    intro z
    simp only [Pi.mul_apply]
    rw [scaled, mul_left_comm (z-a) c, scaled, U.scale z c hφ, U.scale a c hφ, mul_sub]

theorem minimal {l r : ℝ} {M : Pairing l r} {a : ℂ}
    (ex : ∃ (m : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * M.eval z φ)) :
    ∃ (m : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * M.eval z φ) ∧
      (m = 0 ∨ ∃ φ, Test l r φ ∧ U.eval a φ ≠ 0) := by
  classical
  obtain ⟨U,ha,he⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,U,ha,he,?_⟩
  cases hm : Nat.find ex with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    by_contra! hv
    apply Nat.find_min ex (show n < Nat.find ex by rw [hm]; exact Nat.lt_succ_self _)
    refine ⟨lower ha, fun _ h => analytic ha h, ?_⟩
    intro φ hφ
    filter_upwards [he φ hφ, self_mem_nhdsWithin] with z hz hza
    change quotient U a φ z = _
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show z ≠ a from hza))
    rw [scaled, hv φ hφ, sub_zero, hz, hm, pow_succ', mul_assoc]
end Cue.ExactPole
