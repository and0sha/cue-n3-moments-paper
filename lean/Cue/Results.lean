import Cue.WeakGauge
import Cue.Integer
import Cue.Resolved

/-!
# Theorem 3.1: conclusions for the actual Weyl moment

In the log coordinate t, d/dt is the Euler operator. The two
coordinate rays are parametrized by u = exp(t) and s = exp(-t).
No hypothesis about a continuation, a differential equation or a
residue is used in the classical or positive-half-plane theorems.
-/

noncomputable section
namespace Cue.Results
open MeasureTheory Filter Set ZeroLocus Torus
open scoped Topology ContDiff

def RegularCase (k : ℂ) (t : ℝ) : Prop :=
  3 < k.re ∨ t < 0 ∨ ∃ n : ℕ, k = (n : ℂ)

def M (k : ℂ) (s : ℝ) := Physical.original k (Real.exp s)
def F (k : ℂ) (t : ℝ) := Haar.moment t k

theorem converges {k : ℂ} {t : ℝ} (h : RegularCase k t) :
    IntegrableOn (fun a =>
      ((‖deriv (Physical.Λ a) (Real.sqrt (Real.exp (-t)) : ℂ)‖ ^ 2 : ℝ) : ℂ)^k *
      ((‖Δ (0,a)‖^2 : ℝ) : ℂ)) cube := by
  rcases h with h|h|⟨n,rfl⟩
  · exact Physical.original_integrable (.inl (by linarith))
  · exact Physical.original_integrable (.inr h)
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, Complex.cpow_zero, one_mul]
      exact (Complex.continuous_ofReal.comp
        (((smooth_Δ (n := 0)).continuous.comp
          (continuous_const.prodMk continuous_id)).norm.pow 2)).continuousOn.integrableOn_compact
            cube_compact
    | succ n =>
      apply Physical.original_integrable
      left
      norm_num
      positivity

theorem smooth_F {k : ℂ} {t : ℝ} (h : RegularCase k t) :
    ContDiffAt ℝ 6 (F k) t := by
  rcases h with h|h|⟨n,rfl⟩
  · exact (Haar.moment_six h).contDiffAt
  · exact Exterior.moment_six _ h
  · exact Integer.moment_six _ _

/-- Both actual operators in (3.2) vanish in these classical cases.
There are no exclusions on k for t < 0. Both critical radii are
included when Re k > 3 or k is a nonnegative integer. -/
theorem eq32 {k : ℂ} {t : ℝ} (h : RegularCase k t) :
    ContDiffAt ℝ 6 (F k) t ∧ ContDiffAt ℝ 6 (M k) (-t) ∧
    (∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) * iteratedDeriv i (F k) t) = 0 ∧
    (∑ j ∈ Finset.range 7, Gauge.q k j (Complex.exp (↑(-t : ℝ))) *
      iteratedDeriv j (M k) (-t)) = 0 := by
  have hf := smooth_F h
  have hg : ∀ y, F k y = (9:ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * M k (-y) :=
    Physical.moment_eq k
  have hu : Equation.residual k t = 0 := by
    rcases h with h|h|⟨n,rfl⟩
    · exact Equation.classical h t
    · exact Equation.exterior k h
    · exact Integer.equation n t
  exact ⟨hf, LogGauge.physical_contDiffAt k hf hg, hu, (LogGauge.eq32 k hf hg).mp hu⟩

/-- Arbitrary complex parameter and every exterior radius s = exp(x) > 1. -/
theorem exterior (k : ℂ) {x : ℝ} (hx : 0 < x) :
    (∑ j ∈ Finset.range 7, Gauge.q k j (Complex.exp x) * iteratedDeriv j (M k) x) = 0 := by
  simpa only [neg_neg] using
    (eq32 (k := k) (t := -x) (.inr (.inl (neg_neg_of_pos hx)))).2.2.2

variable {l r : ℝ} {φ : ℝ → ℂ}

theorem weak (hlr : l ≤ r) (hφ : ContDiff ℝ ∞ φ)
    (hl : φ =ᶠ[𝓝 l] 0) (hr : φ =ᶠ[𝓝 r] 0) {k : ℂ} (hk : 0 < k.re) :
    (∫ t in l..r, F k t * WeakParts.adjoint φ k t) = 0 ∧
    (∫ x in l..r, M k x * WeakGauge.adjointS φ k x) = 0 :=
  ⟨Equation.weak_positive hlr hφ hl hr hk, WeakGauge.weak_s hlr hφ hl hr hk⟩

/-- The remaining reduction for the continuation of a scalar pairing.
For a representation by separated charts, meromorphy, the pole bounds
and uniqueness follow. The representation itself is an explicit input. -/
theorem continue_pairing (a b : ℝ) (φ : ℝ → ℂ) (D : Resolved.Expansion)
    (hadm : ∀ i, (D.chart i).admissible)
    (h : ∀ k : ℂ, 0 < k.re → Haar.weak a b φ k = D.original k) :
    Meromorphic D.continued ∧
    (∀ k : ℂ, 0 < k.re → D.continued k = Haar.weak a b φ k) ∧
    (∀ k : ℂ, -1 < k.re → AnalyticAt ℂ D.continued k) ∧
    (∀ k : ℂ, ¬ AnalyticAt ℂ D.continued k → ∃ q : ℚ, q ≤ -1 ∧ k = (q : ℂ)) ∧
    (∀ k : ℂ, Resolved.Clears 4 D.continued k) ∧
    (∀ G : ℂ → ℂ, Meromorphic G → (∀ k : ℂ, 0 < k.re → G k = Haar.weak a b φ k) →
      ∀ z : ℂ, G =ᶠ[𝓝[≠] z] D.continued) := by
  exact ⟨D.meromorphic, fun k hk => (D.agreement hk).trans (h k hk).symm,
    fun _ hk => (D.strip hadm hk).1, fun _ hk => D.pole_le hadm hk, D.clears,
    fun _ hm he => D.unique hm (fun k hk => (he k hk).trans (h k hk))⟩

end Cue.Results
