import Cue.ExteriorContinuation
import Mathlib.Analysis.Meromorphic.Order

/-! # Leading Laurent terms with a specified nonzero coefficient -/
noncomputable section
namespace Cue.ExteriorLaurent
open Filter
open scoped Topology

structure Term where
  order : ℤ
  coeff : ℂ

def unit (x : ℂ) : Term := ⟨0,x⟩
def Term.mul (d e : Term) : Term := ⟨d.order+e.order,d.coeff*e.coeff⟩
def Term.div (d e : Term) : Term := ⟨d.order-e.order,d.coeff/e.coeff⟩
def Term.sq (d : Term) := d.mul d

/-- The equation is an identity of germs off the center. This convention
works even when a raw gamma quotient has a zero denominator there. -/
def Leading (k : ℂ) (F : ℂ → ℂ) (d : Term) :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G k ∧ G k ≠ 0 ∧ G k = d.coeff ∧
    ∀ᶠ z in 𝓝[≠] k, F z = (z-k)^d.order * G z

variable {k : ℂ} {F H : ℂ → ℂ} {d e : Term}

theorem regular (ha : AnalyticAt ℂ F k) (hn : F k ≠ 0) :
    Leading k F (unit (F k)) :=
  ⟨F,ha,hn,rfl,Eventually.of_forall fun _ => by simp [unit]⟩

theorem Leading.congr (h : Leading k F d) (he : F =ᶠ[𝓝[≠] k] H) : Leading k H d := by
  obtain ⟨U,ha,hn,hc,hf⟩ := h
  exact ⟨U,ha,hn,hc,he.symm.trans hf⟩

theorem Leading.mul (hf : Leading k F d) (hh : Leading k H e) :
    Leading k (fun z => F z * H z) (d.mul e) := by
  obtain ⟨U,ha,hn,hc,hu⟩ := hf
  obtain ⟨V,hb,hm,hd,hv⟩ := hh
  refine ⟨fun z => U z*V z,ha.mul hb,mul_ne_zero hn hm,congrArg₂ (· * ·) hc hd,?_⟩
  filter_upwards [hu,hv,self_mem_nhdsWithin] with z hz hw h
  rw [hz,hw,Term.mul,zpow_add₀ (sub_ne_zero.mpr (show z ≠ k from h))]
  ring

theorem Leading.sq (h : Leading k F d) : Leading k (fun z => F z ^ 2) d.sq := by
  simpa only [pow_two] using h.mul h

theorem Leading.div (hf : Leading k F d) (hh : Leading k H e) :
    Leading k (fun z => F z / H z) (d.div e) := by
  obtain ⟨U,ha,hn,hc,hu⟩ := hf
  obtain ⟨V,hb,hm,hd,hv⟩ := hh
  refine ⟨fun z => U z/V z,ha.div hb hm,div_ne_zero hn hm,congrArg₂ (· / ·) hc hd,?_⟩
  filter_upwards [hu,hv,self_mem_nhdsWithin] with z hz hw h
  rw [hz,hw,Term.div,zpow_sub₀ (sub_ne_zero.mpr (show z ≠ k from h))]
  ring

theorem Leading.order (h : Leading k F d) (hm : MeromorphicAt F k) :
    meromorphicOrderAt F k = (d.order : WithTop ℤ) := by
  obtain ⟨U,ha,hn,_,he⟩ := h
  exact (meromorphicOrderAt_eq_int_iff hm).mpr ⟨U,ha,hn,he⟩

theorem Leading.limit (h : Leading k F d) :
    d.coeff ≠ 0 ∧ Tendsto (fun z => F z / (z-k)^d.order) (𝓝[≠] k) (𝓝 d.coeff) := by
  obtain ⟨U,ha,hn,hc,he⟩ := h
  rw [← hc]
  refine ⟨hn,(ha.continuousAt.continuousWithinAt (s := {k}ᶜ)).tendsto.congr' ?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with z hz h
  rw [hz,mul_div_cancel_left₀ _ (zpow_ne_zero _ (sub_ne_zero.mpr (show z ≠ k from h)))]

end Cue.ExteriorLaurent
