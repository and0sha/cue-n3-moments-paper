import Cue.InteriorRestriction
import Cue.SmoothTesting

/-! # Specialization at every globally regular parameter

If the global family is regular at a candidate negative integer, its
residue density vanishes identically in the interior. The finite part
then represents its ordinary value, including every real derivative. -/
noncomputable section
namespace Cue.InteriorSpecialize
open Complex Filter Set MeasureTheory JetSlope JetDivision DistributionAxis
  AnglePhysical AnglePoles InteriorJets InteriorPairing InteriorRestriction InteriorLaurent
open scoped ContDiff Topology

variable {z : ℂ} {U : Set ℂ} {B : AngleJet.Family} {a : ℂ} {s : ℝ} {φ : Test}

theorem vanish (h : Chart a U B) (ha : DistributionOrder.Regular M a) (hs : s ∈ V) :
    B a s = 0 := by
  by_contra hn
  obtain ⟨ψ,hψ,ht⟩ := SmoothTesting.detect openV (fun _ hx => hx.1)
    (h.jets.smooth openV h.center) hs hn
  obtain ⟨H,r,hg⟩ := ha
  exact ht (((comparison h hψ hg).1 rfl).1)

theorem physical (h : Chart a U B) (ha : DistributionOrder.Regular M a)
    (hs : tsupport φ ⊆ V) :
    DistributionOrder.value M a φ = ∫ s, lower a B a s * φ s := by
  obtain ⟨H,r,hg⟩ := ha
  exact (DistributionOrder.eval hg _).trans (((comparison h hs hg).1 rfl).2)

theorem equation (h : Chart a U B) (ha : DistributionOrder.Regular M a) (hs : s ∈ V) :
    EulerReal.L Gauge.q a (lower a B a) s = 0 ∧
    EulerReal.L Gauge.p a (EulerReal.twist a (lower a B a)) s⁻¹ = 0 := by
  have he : B a =ᶠ[𝓝 s] 0 := (openV.eventually_mem hs).mono fun _ ht => vanish h ha ht
  have hc := ((smooth_part h).smooth openV h.center).contDiffAt (openV.mem_nhds hs)
  exact (EulerReal.gauge a hs.1 (hc.of_le
    (show (↑(6:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top))
    (removable h hs he)).2

theorem extended (h : Chart a U B) (ha : DistributionOrder.Regular M a)
    (hz : z ∈ U) (hn : z ≠ a) (hs : s ∈ V) : lower a B z s = actual z s := by
  simpa only [AngleJet.jet,iteratedDeriv_zero,vanish h ha hs,zero_div,zero_add] using
    (expansion h hz hn hs 0).symm

theorem ordinary (h : Chart a U B) (ha : Nonpole a) (hs : s ∈ V) :
    lower a B a s = actual a s := by
  have hc := (smooth_part h).basic.par s hs a h.center
  have he : AnalyticAt ℂ (fun z => actual z s) a := by
    simpa only [AngleJet.jet,iteratedDeriv_zero,AngleRegional.divide,actual] using
      (AngleRegional.standard hs).ordinary ha 0
  apply ((hc.frequently_eq_iff_eventually_eq he).mp _).self_of_nhds
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.opened.mem_nhds h.center),
    self_mem_nhdsWithin] with z hz hn
  simpa only [AngleJet.jet,iteratedDeriv_zero,h.vanishes ha s hs,zero_div,zero_add] using
    (expansion h hz hn hs 0).symm

end Cue.InteriorSpecialize
