import Cue.InteriorSpecialize
import Cue.HaarClassical

/-! # The smooth meromorphic density on both interior intervals

One neighborhood works for every real derivative and for every test
whose support is contained in the union of the two intervals. -/
noncomputable section
namespace Cue.InteriorCertificate
open Filter Set MeasureTheory JetSlope JetDivision DistributionAxis AnglePhysical
  AnglePoles InteriorJets InteriorPairing InteriorRestriction InteriorLaurent
  AngleJet EulerReal MatrixWeyl
open scoped Topology ContDiff

variable {a : ℂ} {s : ℝ}

theorem continuation (s : ℝ) (hs : s ∈ V) :
    (∀ k : ℂ, -1 < k.re → actual k s = moment k s) ∧
      (∀ j, Meromorphic (fun z => jet actual j z s)) ∧
      (∀ k, Nonpole k → ContDiffAt ℝ ∞ (actual k) s ∧
        (∀ j, AnalyticAt ℂ (fun z => jet actual j z s) k) ∧
        L Gauge.q k (actual k) s = 0 ∧
        L Gauge.p k (twist k (actual k)) s⁻¹ = 0) := by
  refine ⟨fun k hk => (original (safe hs) hk).trans (MatrixWeyl.value k s).symm,
    fun j => (AngleRegional.standard hs).mero j,fun k hk => ?_⟩
  have hc : ContDiffAt ℝ ∞ (actual k) s :=
    contDiffAt_const.mul ((AngleRegional.standard hs).smooth k)
  refine ⟨hc,(AngleRegional.standard hs).ordinary hk,?_⟩
  exact (gauge k hs.1 (hc.of_le
    (show (↑(6:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top))
    (InteriorEquation.extended hs k)).2

def Expansion (a : ℂ) :=
  ∃ (U : Set ℂ) (A : ℝ → ℂ) (H : Family),
    IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ A V ∧ Jets U V H ∧
    (∀ s ∈ V, L Gauge.q a A s = 0 ∧ L Gauge.p a (twist a A) s⁻¹ = 0) ∧
    (Nonpole a → ∀ s ∈ V, A s = 0 ∧ H a s = actual a s) ∧
    (∀ z ∈ U, z ≠ a → Nonpole z ∧ ∀ s ∈ V, ∀ j,
      jet actual j z s = iteratedDeriv j A s / (z-a) + jet H j z s) ∧
    (∀ φ : Test, tsupport φ ⊆ V →
      AnalyticAt ℂ (pair H φ) a ∧ ∀ᶠ z in 𝓝[≠] a,
        DistributionOrder.value M z φ = (∫ s, A s * φ s)/(z-a) + pair H φ z) ∧
    (DistributionOrder.Regular M a →
      (∀ s ∈ V, A s = 0 ∧ L Gauge.q a (H a) s = 0 ∧
        L Gauge.p a (twist a (H a)) s⁻¹ = 0) ∧
      ∀ φ : Test, tsupport φ ⊆ V → DistributionOrder.value M a φ = pair H φ a)

theorem expansion (a : ℂ) : Expansion a := by
  obtain ⟨U,B,h⟩ := chart a
  refine ⟨U,B a,lower a B,h.opened,h.center,h.jets.smooth openV h.center,
    smooth_part h,fun _ hs => euler h h.center hs,
    fun ha _ hs => ⟨h.vanishes ha _ hs,InteriorSpecialize.ordinary h ha hs⟩,
    fun _ hz hn => ⟨(h.clears _ hz hn).1,fun _ hs => InteriorLaurent.expansion h hz hn hs⟩,
    fun φ hp => ?_,fun ha => ?_⟩
  · obtain ⟨H,r,hg⟩ := DistributionPoles.four a
    obtain ⟨hh,he⟩ := InteriorRestriction.finite h hp
    refine ⟨hh,?_⟩
    filter_upwards [DistributionGerm.near hg,he] with z hz hu
    exact (hz.2.1 φ).trans hu
  · exact ⟨fun _ hs => ⟨InteriorSpecialize.vanish h ha hs,InteriorSpecialize.equation h ha hs⟩,
      fun _ hs => InteriorSpecialize.physical h ha hs⟩

end Cue.InteriorCertificate
