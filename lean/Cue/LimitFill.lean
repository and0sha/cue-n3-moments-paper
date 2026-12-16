import Cue.LimitPole
import Cue.CrossBasic

/-! # Filling removable singularities of a parameter family -/
noncomputable section
namespace Cue.LimitFill
open PrincipalPart Filter Complex Set ResidueParameter
open scoped Topology

variable {F H : ℂ → ℂ} {z : ℂ}

open Classical in
def fill (F : ℂ → ℂ) (z : ℂ) := if h : Regular z F then h.choose z else 0

theorem value (h : AnalyticAt ℂ H z) (he : F =ᶠ[𝓝[≠] z] H) : fill F z = H z := by
  have hr : Regular z F := ⟨H,h,he⟩
  rw [fill,dif_pos hr]
  obtain ⟨ha,h'⟩ := hr.choose_spec
  exact tendsto_nhds_unique
    (ha.continuousAt.continuousWithinAt (s := {z}ᶜ) |>.tendsto)
    (h.continuousAt.continuousWithinAt.tendsto.congr' (he.symm.trans h'))

theorem equal (ha : AnalyticAt ℂ F z) : fill F z = F z :=
  value ha (EventuallyEq.refl _ _)

theorem local_eq (h : AnalyticAt ℂ H z) (he : F =ᶠ[𝓝[≠] z] H) : fill F =ᶠ[𝓝 z] H := by
  have hx : ∀ᶠ x in 𝓝 z, x ≠ z → F x = H x := eventually_nhdsWithin_iff.mp he
  filter_upwards [h.eventually_analyticAt,eventually_eventually_nhds.mpr hx] with x ha hb
  by_cases h' : x = z
  · subst x; exact value h he
  apply value ha
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hb,eventually_ne_nhds h'] with y hy hy' using hy hy'

theorem analytic (h : Regular z F) : AnalyticAt ℂ (fill F) z := by
  obtain ⟨g,hg,he⟩ := h
  exact hg.congr (local_eq hg he).symm

theorem right_frequently : ∃ᶠ z in 𝓝[≠] (0:ℂ), 0 < z.re ∧ z.im ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)+(t:ℂ)*I) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Continuous (fun t : ℝ => (t:ℂ)+(t:ℂ)*I) := by fun_prop
      simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    intro he
    have ha := congrArg im (show (t:ℂ)+t*I = 0 from he)
    simp at ha
    exact hp.ne ha.symm
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := ht
  simpa using And.intro h h.ne'

theorem agree (ha : AnalyticAt ℂ F 0) (hb : AnalyticAt ℂ H 0)
    (h : ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → x.im ≠ 0 → F x = H x) : F =ᶠ[𝓝 0] H := by
  have hh := (ha.sub hb).frequently_zero_iff_eventually_zero.mp
    ((right_frequently.and_eventually (h.filter_mono nhdsWithin_le_nhds)).mono
      (fun _ hh => sub_eq_zero.mpr (hh.2 hh.1.1 hh.1.2)))
  exact hh.mono fun _ h => sub_eq_zero.mp h

end Cue.LimitFill
