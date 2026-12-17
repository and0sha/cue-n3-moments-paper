import Cue.InteriorPairing

/-! # Matching the local Laurent expansion with the global continuation

The residue, the finite part and the non-polar values are tested on any
compact subset of the two interior intervals. -/
noncomputable section
namespace Cue.InteriorRestriction
open Complex Filter Set Metric MeasureTheory AngleJet JetSlope JetDivision
  DistributionAxis AnglePhysical AngleEntire AnglePoles InteriorJets InteriorPairing
open scoped ContDiff Topology

variable {U : Set ℂ} {B : Family} {a : ℂ} {φ : Test}

theorem residue (h : Chart a U B) (hs : tsupport φ ⊆ V) :
    Endpoint.HasResidue (M φ) a (pair B φ a) := by
  refine ⟨pair B φ,InteriorPairing.analytic h.opened h.jets.basic hs h.center,rfl,?_⟩
  filter_upwards [germ hs a,mem_nhdsWithin_of_mem_nhds (h.opened.mem_nhds h.center),
    self_mem_nhdsWithin] with z hz hu hn
  rw [hz,InteriorPairing.restrict,InteriorPairing.restrict,← integral_const_mul]
  apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
  intro s ht
  simp only [(h.clears z hu hn).2 s (hs ht),mul_assoc]

theorem finite (h : Chart a U B) (hs : tsupport φ ⊆ V) :
    AnalyticAt ℂ (pair (lower a B) φ) a ∧
      ∀ᶠ z in 𝓝[≠] a, M φ z = pair B φ a / (z-a) + pair (lower a B) φ z := by
  have hg := (InteriorLaurent.smooth_part h).basic
  refine ⟨InteriorPairing.analytic h.opened hg hs h.center,?_⟩
  filter_upwards [germ hs a,mem_nhdsWithin_of_mem_nhds (h.opened.mem_nhds h.center),
    self_mem_nhdsWithin] with z hz hu hn
  have h₁ := InteriorPairing.integrable h.jets.basic hs h.center
  have h₂ := InteriorPairing.integrable hg hs hu
  rw [hz,pair,pair,pair,← integral_div,← integral_add (h₁.div_const _) h₂]
  apply integral_congr_ae
  filter_upwards with s
  by_cases ht : s ∈ tsupport φ
  · have he : actual z s = B a s / (z-a) + lower a B z s := by
      simpa only [jet,iteratedDeriv_zero] using InteriorLaurent.expansion h hu hn (hs ht) 0
    rw [he]
    ring
  · simp only [image_eq_zero_of_notMem_tsupport ht,mul_zero,zero_div,add_zero]

theorem comparison {m : ℕ} {H : DistributionDisk.Family axis} {r : ℝ}
    (h : Chart a U B) (hs : tsupport φ ⊆ V) (hg : DistributionOrder.Chart M a m H r) :
    (m = 0 → pair B φ a = 0 ∧ H φ a = pair (lower a B) φ a) ∧
    (m = 1 → H φ a = pair B φ a) ∧ (1 < m → H φ a = 0) := by
  obtain ⟨ha,he⟩ := finite h hs
  obtain ⟨G,hG,heq,hp⟩ := residue h hs
  have hj := hg.disk.hol φ a hg.disk.center
  refine ⟨?_,?_,?_⟩
  · intro hm
    subst m
    have h₀ : pair B φ a = 0 := by
      have hw : AnalyticAt ℂ (fun z => (z-a)*H φ z) a :=
        (analyticAt_id.sub analyticAt_const).mul hj
      have ht : ∀ᶠ z in 𝓝[≠] a, G z = (z-a)*H φ z := by
        filter_upwards [hp,hg.clears] with z hz hh
        rw [hz,hh,pow_zero,one_mul]
      rw [← heq,((hG.frequently_eq_iff_eventually_eq hw).mp ht.frequently).self_of_nhds]
      simp
    refine ⟨h₀,((hj.frequently_eq_iff_eventually_eq ha).mp ?_).self_of_nhds⟩
    apply Eventually.frequently
    filter_upwards [he,hg.clears] with z hz hh
    rw [hh,pow_zero,one_mul,hz,h₀,zero_div,zero_add]
  · intro hm
    subst m
    rw [← heq]
    apply ((hj.frequently_eq_iff_eventually_eq hG).mp _).self_of_nhds
    apply Eventually.frequently
    filter_upwards [hp,hg.clears] with z hz hh
    rw [hh,pow_one,hz]
  · intro hm
    have hw : AnalyticAt ℂ (fun z => (z-a)^(m-1)*G z) a :=
      ((analyticAt_id.sub analyticAt_const).pow _).mul hG
    have ht : ∀ᶠ z in 𝓝[≠] a, H φ z = (z-a)^(m-1)*G z := by
      filter_upwards [hp,hg.clears] with z hz hh
      rw [hz,hh,← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact ((hj.frequently_eq_iff_eventually_eq hw).mp ht.frequently).self_of_nhds.trans
      (by simp [show m-1 ≠ 0 by omega])

end Cue.InteriorRestriction
