import Cue.InteriorJets
import Cue.EulerReal

/-! # Interior Laurent expansion with smooth residue and finite part -/
noncomputable section
namespace Cue.InteriorLaurent
open Complex Filter Set Metric AngleJet JetSlope JetDivision AnglePhysical AnglePoles
  AngleRegional AngleEntire InteriorJets InteriorEquation
open scoped ContDiff Topology

variable {U : Set ℂ} {A B : Family} {a z : ℂ} {s : ℝ}

theorem limit (h : Jets U V A) (ha : a ∈ U) (hs : s ∈ V)
    (he : ∀ᶠ z in 𝓝[≠] a, Ode z (A z) s) : Ode a (A a) s := by
  have hh : AnalyticAt ℂ (fun z =>
      ∑ j ∈ Finset.range 7, OrdBase.q z j s * iteratedDeriv j (A z) s) a :=
    Finset.analyticAt_fun_sum _ fun j _ => (par j a s).mul ((h.good j).par s hs a ha)
  exact (hh.frequently_zero_iff_eventually_zero.mp he.frequently).self_of_nhds

theorem on_axis (h : Chart a U B) (hz : z ∈ U) (hn : z ≠ a) (hs : s ∈ V) :
    Ode z (B z) s :=
  local_eq (InteriorEquation.mul (c := z-a) (extended hs z))
    ((openV.eventually_mem hs).mono fun t ht => ((h.clears z hz hn).2 t ht).symm)

theorem ode (h : Chart a U B) (hz : z ∈ U) (hs : s ∈ V) :
    Ode z (B z) s := by
  by_cases hn : z = a
  · subst z
    refine limit h.jets hz hs ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h.opened.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hne using on_axis h hw hne hs
  · exact on_axis h hz hn hs

theorem euler (h : Chart a U B) (hz : z ∈ U) (hs : s ∈ V) :
    EulerReal.L Gauge.q z (B z) s = 0 ∧
    EulerReal.L Gauge.p z (EulerReal.twist z (B z)) s⁻¹ = 0 := by
  have hc := (h.jets.smooth openV hz).contDiffAt (openV.mem_nhds hs)
  exact (EulerReal.gauge z hs.1 (hc.of_le
    (show (↑(6:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top))
    (ode h hz hs)).2

theorem expansion (h : Chart a U B) (hz : z ∈ U) (hn : z ≠ a) (hs : s ∈ V) (j : ℕ) :
    jet actual j z s = jet B j a s / (z-a) + jet (lower a B) j z s := by
  have he : B z =ᶠ[𝓝 s] fun t => (z-a)*actual z t :=
    (openV.eventually_mem hs).mono (fun t ht => (h.clears z hz hn).2 t ht)
  have hj : jet B j z s = (z-a)*jet actual j z s :=
    (he.iteratedDeriv_eq j).trans (iteratedDeriv_const_mul_field _ _)
  rw [h.jets.jet_slope h.opened openV h.center j hz hs,off _ hn]
  dsimp only
  rw [hj]
  field_simp [sub_ne_zero.mpr hn]
  ring

theorem smooth_part (h : Chart a U B) : Jets U V (lower a B) :=
  h.jets.lowered h.opened openV h.center

theorem removable (h : Chart a U B) (hs : s ∈ V) (he : B a =ᶠ[𝓝 s] 0) :
    Ode a (lower a B a) s := by
  refine limit (smooth_part h) h.center hs ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.opened.mem_nhds h.center),
    self_mem_nhdsWithin] with w hw hn
  apply local_eq (extended hs w)
  filter_upwards [he,openV.eventually_mem hs] with t ht ht'
  rw [off _ (show w ≠ a from hn)]
  dsimp only
  rw [(h.clears _ hw hn).2 _ ht',show B a t = 0 from ht,sub_zero]
  field_simp [sub_ne_zero.mpr (show w ≠ a from hn)]

end Cue.InteriorLaurent
