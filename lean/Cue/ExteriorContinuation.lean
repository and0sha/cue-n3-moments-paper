import Cue.ExteriorFinal

/-! # Meromorphic interpretation of the three expressions, including resonances -/
noncomputable section
namespace Cue.ExteriorContinuation
open Complex Cone Filter Set EdgeFactors EdgeResidue CompleteAbsolute ExteriorStrip AbsoluteForm
open scoped Real Topology
variable {k : ℂ}

def test (x : ℂ) := sin (4*x*π) * sin (3*x*π)

theorem test_ne (x : ℂ) : test x ≠ 0 ↔ Nonresonant x := by
  have h (a : ℂ) : sin (a*π) ≠ 0 ↔ ∀ m : ℤ, a ≠ m := by
    constructor
    · exact fun h m hm => h (by rw [hm,sin_int_mul_pi])
    · intro h he
      obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp he
      exact h m (mul_right_cancel₀ AbsoluteGamma.pn hm)
  rw [test,mul_ne_zero_iff,h,h,Nonresonant]

theorem nearby (k : ℂ) : ∀ᶠ z in 𝓝[≠] k, Nonresonant z := by
  have hd : Differentiable ℂ test := by unfold test;fun_prop
  have he : ∀ᶠ z in 𝓝[≠] k, test z ≠ 0 := by
    refine (hd.analyticAt k).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hh
    have hz : test =ᶠ[𝓝 k] fun _ => 0 :=
      (hd.analyticAt k).frequently_zero_iff_eventually_zero.mp hh.frequently
    have ha : AnalyticOnNhd ℂ test univ := fun x _ => hd.analyticAt x
    exact ((test_ne I).mpr (ResidueParameter.off_axis (by simp)))
      (ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
        isPreconnected_univ (mem_univ k) hz (mem_univ I))
  exact he.mono fun z hz => (test_ne z).mp hz

theorem germs (f : Face) (k : ℂ) : B f =ᶠ[𝓝[≠] k] exterior f :=
  (nearby k).mono fun _ hz => convert_formula hz f

theorem meromorphic (f : Face) : Meromorphic (exterior f) := by
  intro k
  have h : MeromorphicAt (B f) k :=
    ((analyticP f).analyticAt k).meromorphicAt.div ((analyticQ f).analyticAt k).meromorphicAt
  exact h.congr (germs f k)

theorem analytic (f : Face) (hk : Nonresonant k) : AnalyticAt ℂ (exterior f) k := by
  have ha : AnalyticAt ℂ (B f) k :=
    ((analyticP f).analyticAt k).div ((analyticQ f).analyticAt k) (ExteriorTransfer.Q_ne hk f)
  apply ha.congr
  filter_upwards [((show Continuous test by unfold test;fun_prop).continuousAt.eventually_ne
    ((test_ne k).mpr hk))] with z hz
  exact convert_formula ((test_ne z).mp hz) f

theorem shifted {n : ℕ} (f : Face) (hn : bound k < n) :
    answer false f n =ᶠ[𝓝[≠] k] exterior f := by
  have hc : Continuous bound := by unfold bound lower upper;fun_prop
  filter_upwards [nearby k,mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt hc continuous_const).mem_nhds hn)] with z hz hw
  exact ExteriorTransfer.answer_eq hz hw f

end Cue.ExteriorContinuation
