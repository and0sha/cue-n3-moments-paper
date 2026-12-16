import Cue.PositiveGerm
import Cue.SeriesSamples

/-! # A scale-independent test of the three ratios
The only proposed equalities involve absolutely convergent integrals.
No parameterized cutoff, individual gamma normalization or nonzero
denominator is required in this criterion for the meromorphic germs. -/
noncomputable section
namespace Cue.PrincipalRatios
open Complex Filter EdgeFactors EdgeResidue ResidueParameter SeriesSamples
open PrincipalPart ResidueNormalized Mellin PrincipalCharts
open scoped Real Topology

variable {k : ℂ} {f : Face}

def ratio : Face → ℂ → ℂ
  | .triple => fun _ => 1
  | .radial => fun z => 2 * cos (π*z)
  | .pair => fun z => -cot (π*z)

def Three :=
  ∀ f : Face, OnStrip (fun z => N true f z = ratio f z * N false f z)

def Cancel (f : Face) (k : ℂ) :=
  Regular (root f k) (fun w => EdgeMellin.transform true k w -
    ratio f k * EdgeMellin.transform false k w)

theorem opened (hk : k ∈ domain) : ∀ᶠ z in 𝓝 k, z ∈ domain := by
  have h (a : ℂ) (ha : ∀ n : ℤ, a*k ≠ (n:ℂ)) :
      ∀ᶠ z in 𝓝 k, ∀ n : ℤ, a*z ≠ (n:ℂ) := by
    have hc : Continuous (fun z => sin (a*z*π)) := by fun_prop
    have hn : sin (a*k*π) ≠ 0 := by
      intro he
      obtain ⟨n,h⟩ := sin_eq_zero_iff.mp he
      exact ha n (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) h)
    filter_upwards [hc.continuousAt.eventually_ne hn] with z hz n he
    exact hz (by rw [he,sin_int_mul_pi])
  filter_upwards [h 4 hk.2.1,h 3 hk.2.2,
    (isOpen_lt continuous_const continuous_re).mem_nhds hk.1] with z h₄ h₃ hz
  exact ⟨hz,h₄,h₃⟩

theorem regular (f : Face) : AnalyticOnNhd ℂ (ratio f) domain := by
  intro z hz
  have h : ∀ᶠ y in 𝓝 z, y ∈ domain := opened hz
  cases f
  · exact analyticAt_const
  · exact (((radial_analytic true) z hz).div ((radial_analytic false) z hz)
      (gammaRatios hz.2).1).congr (h.mono fun _ hy => (gammaRatios hy.2).2.2.1)
  · exact (((pair_analytic true) z hz).div ((pair_analytic false) z hz)
      (gammaRatios hz.2).2.1).congr (h.mono fun _ hy => (gammaRatios hy.2).2.2.2)

theorem cancel_iff (hk : k ∈ domain) :
    Cancel f k ↔ amplitude true f k = ratio f k * amplitude false f k := by
  rw [Cancel,iff_zero (PrincipalPart.sub (residue true f hk)
    (scale (residue false f hk) (ratio f k))),sub_eq_zero]

theorem integral_iff (hk : Narrow k) :
    Cancel f k ↔ N true f k = ratio f k * N false f k := by
  rw [cancel_iff hk.1,SeriesSamples.eq _ _ hk,SeriesSamples.eq _ _ hk,
    mul_left_comm (ratio f k),mul_right_inj' (SeriesSamples.ne f hk.1)]

theorem criterion : Three ↔ ∀ f, ∀ k ∈ domain, Cancel f k := by
  constructor
  · intro ht f k hk
    rw [cancel_iff hk]
    exact propagate (varies true f) ((regular f).mul (varies false f)) (ht f)
      (fun z hz he => (cancel_iff hz.1).mp ((integral_iff hz).mpr he)) hk
  · intro h f
    exact of_all (fun k hk => (integral_iff hk).mp (h f k hk.1))

theorem from_five (h : Five) : Three := by
  obtain ⟨z,hz⟩ := iff_samples.mp h
  apply criterion.mpr
  intro f k hk
  obtain ⟨a,b,c,d,e⟩ := EdgeRatios.scaled_ratios hz hk
  rw [cancel_iff hk]
  cases f
  · simpa [ratio] using a
  · exact (div_eq_iff b).mp d
  · exact (div_eq_iff c).mp e

theorem germs : Three ↔ ∀ f, ∀ k ∈ domain, ∀ᶠ z in 𝓝[≠] k,
    amplitude false f z ≠ 0 ∧ amplitude true f z / amplitude false f z = ratio f z := by
  constructor
  · intro h f k hk
    filter_upwards [(opened hk).filter_mono nhdsWithin_le_nhds,PositiveGerm.germ f hk]
      with z hz hn
    exact ⟨hn,(div_eq_iff hn).mpr ((cancel_iff hz).mp (criterion.mp h f z hz))⟩
  · intro h f
    obtain ⟨z,hz,he⟩ := accumulation
    refine ⟨z,hz,Eventually.frequently ?_⟩
    filter_upwards [he,h f z hz.1] with k hk hh
    exact ⟨hk,(integral_iff hk).mp ((cancel_iff hk.1).mpr ((div_eq_iff hh.1).mp hh.2))⟩

end Cue.PrincipalRatios
