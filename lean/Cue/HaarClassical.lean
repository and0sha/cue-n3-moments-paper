import Cue.EulerReal
import Cue.OriginGerm

/-! # Classical part of Theorem 3.1 for normalized matrix Haar measure -/
noncomputable section
namespace Cue.HaarClassical
open Complex Filter Set MeasureTheory MatrixWeyl EulerReal AnglePhysical InversionMeasure
open scoped Topology ContDiff

def Equations (k : ℂ) (s : ℝ) :=
  Converges k s ∧ ContDiffAt ℝ 6 (moment k) s ∧ ContDiffAt ℝ 6 (F k) s⁻¹ ∧
    L Gauge.q k (moment k) s = 0 ∧ L Gauge.p k (F k) s⁻¹ = 0

variable {s : ℝ} {k : ℂ}

theorem core (hs : 0 < s) (hi : Converges k s) (hf : ContDiffAt ℝ 6 (moment k) s)
    (he : InteriorEquation.Ode k (moment k) s) : Equations k s :=
  ⟨hi,hf,gauge k hs hf he⟩

theorem regular (hs : 0 < s) (h : Results.RegularCase k (-Real.log s)) :
    Equations k s := by
  have hi := Results.converges h
  rw [neg_neg,Real.exp_log hs] at hi
  obtain ⟨hf,he⟩ := OrdFinal.original hs h
  exact core hs ((convergence k s).mpr hi) (by rwa [identity]) (by rwa [identity])

/-- The entire outer interval, with no parameter restriction. -/
theorem exterior (k : ℂ) (hs : 1 < s) : Equations k s :=
  regular (by linarith) (.inr (.inl (neg_neg_of_pos (Real.log_pos hs))))

/-- Both critical radii are included. -/
theorem walls (hs : 0 < s) (hk : 3 < k.re ∨ ∃ n : ℕ, k = (n:ℂ)) : Equations k s :=
  regular hs (hk.imp_right Or.inr)

theorem smooth (hs : inside s) (hk : -1 < k.re) :
    ContDiffAt ℝ ∞ (moment k) s ∧
      ∀ j, AnalyticAt ℂ (fun z => iteratedDeriv j (moment z) s) k := by
  rw [identity]
  exact ⟨AngleRegional.smooth hs hk,AngleRegional.analytic hs hk⟩

/-- No exceptional roots of the leading coefficient are excluded. -/
theorem interior (hs : 0 < s) (hu : s < 1) (hn : s ≠ 1/9) (hk : -1 < k.re) :
    Equations k s := by
  have h : inside s := ⟨hs,hu,hn⟩
  obtain ⟨hf,he⟩ := InteriorEquation.physical h hk
  refine core hs ((convergence k s).mpr (AnglePhysical.integrable (safe h) hk)) ?_ ?_
  · rw [identity]
    exact hf.of_le (show (↑(6:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  · rwa [identity]

theorem almost :
    ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ∀ k : ℂ, -1 < k.re →
      Converges k s ∧ AnalyticAt ℂ (fun z => moment z s) k := by
  filter_upwards [WeylAE.almost] with s hs k hk
  rw [identity,convergence]
  exact hs k hk

theorem germ :
    ∃ G : ℂ → ℂ → ℂ,
      (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
        AnalyticAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (k,z)) ∧
      (∀ k : ℂ, -1 < k.re → ∀ s ∈ Ico (0:ℝ) (1/9), Converges k s ∧ G k s = moment k s) ∧
      (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
        ∑ j ∈ Finset.range 7, Gauge.q k j z * (OriginEuler.theta^[j] (G k)) z = 0) ∧
      (∀ k : ℂ, -1 < k.re → ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball 0 (1/9)) →
        (∀ t ∈ Ioo (0:ℝ) (1/9), g t = moment k t) →
          EqOn g (G k) (Metric.ball 0 (1/9))) := by
  rw [identity]
  refine ⟨OriginIdentity.extension,fun _ _ hk hz => OriginIdentity.holomorphic hk hz,?_,
    fun k _ _ hz => OriginGerm.equation k hz,fun _ hk _ => OriginGerm.unique_extension hk⟩
  intro k hk s hs
  rw [convergence]
  exact OriginGerm.agrees hk hs

end Cue.HaarClassical
