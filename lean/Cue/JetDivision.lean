import Cue.JetSlope

/-! # Commutation of real jets with parameter division -/
noncomputable section
namespace Cue.JetDivision
open Complex Filter Set Metric AngleJet JetSlope
open scoped ContDiff Topology

variable {U : Set ℂ} {V : Set ℝ} {F G : Family} {a z : ℂ} {s : ℝ}

theorem uniform (h : ContinuousAt (Function.uncurry G) (a,s)) :
    TendstoUniformlyOnFilter G (G a) (𝓝[≠] a) (𝓝 s) := by
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  have hh : ContinuousAt (fun p : ℂ × ℝ => dist (G a p.2) (G p.1 p.2)) (a,s) :=
    (h.comp (x := (a,s)) (f := fun p : ℂ × ℝ => (a,p.2))
      (continuous_const.prodMk continuous_snd).continuousAt).dist h
  have he : ∀ᶠ p in 𝓝 (a,s), dist (G a p.2) (G p.1 p.2) < ε :=
    hh.eventually (gt_mem_nhds (by simpa using hε : dist (G a s) (G a s) < ε))
  rw [nhds_prod_eq] at he
  exact he.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)

theorem derivative (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ U)
    (hf : Good U V F) (hg : Good U V G)
    (hd : ∀ z ∈ U, ∀ s ∈ V, HasDerivAt (F z) (G z s) s) (hz : z ∈ U) (hs : s ∈ V) :
    HasDerivAt (lower a F z) (lower a G z s) s := by
  have he (w : ℂ) (hw : w ∈ U) (hn : w ≠ a) (t : ℝ) (ht : t ∈ V) :
      HasDerivAt (lower a F w) (lower a G w t) t := by
    rw [off F hn,off G hn]
    exact ((hd w hw t ht).sub (hd a ha t ht)).div_const _
  by_cases hn : z = a
  · subst z
    refine hasDerivAt_of_tendstoUniformlyOnFilter
      (uniform (center hu hv hg ha hs)) (f := lower a F) ?_ ?_
    · filter_upwards [((hu.eventually_mem ha).filter_mono nhdsWithin_le_nhds |>.and
        self_mem_nhdsWithin).prod_mk (hv.eventually_mem hs)] with p hp
      exact he _ hp.1.1 hp.1.2 _ hp.2
    · filter_upwards [hv.eventually_mem hs] with t ht
      exact (analytic hf ha ht a ha).continuousAt.continuousWithinAt
  · exact he z hz hn s hs

structure Jets (U : Set ℂ) (V : Set ℝ) (F : Family) : Prop where
  good : ∀ j, Good U V (jet F j)
  deriv : ∀ j, ∀ z ∈ U, ∀ s ∈ V, HasDerivAt (jet F j z) (jet F (j+1) z s) s

theorem Jets.basic (h : Jets U V F) : Good U V F := by
  simpa only [jet,iteratedDeriv_zero] using h.good 0

theorem Jets.smooth (h : Jets U V F) (hv : IsOpen V) (hz : z ∈ U) :
    ContDiffOn ℝ ∞ (F z) V := by
  have hc (n j : ℕ) : ContDiffOn ℝ n (jet F j z) V := by
    induction n generalizing j with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun _ hs => (h.deriv j z hz _ hs).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hv]
      refine ⟨fun _ hs => (h.deriv j z hz _ hs).differentiableAt.differentiableWithinAt,
        by simp,?_⟩
      exact (ih (j+1)).congr (fun s hs => (h.deriv j z hz s hs).deriv)
  exact contDiffOn_infty.mpr (fun n => by simpa only [jet,iteratedDeriv_zero] using hc n 0)

theorem Jets.jet_slope (h : Jets U V F) (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ U)
    (j : ℕ) (hz : z ∈ U) (hs : s ∈ V) :
    jet (lower a F) j z s = lower a (jet F j) z s := by
  induction j generalizing s with
  | zero => simp only [jet,lower,iteratedDeriv_zero]
  | succ j ih =>
    have he : jet (lower a F) j z =ᶠ[𝓝 s] lower a (jet F j) z :=
      (hv.eventually_mem hs).mono (fun _ ht => ih ht)
    rw [jet,iteratedDeriv_succ]
    exact he.deriv_eq.trans (derivative hu hv ha (h.good j) (h.good (j+1)) (h.deriv j) hz hs).deriv

theorem congr (hu : IsOpen U) (hv : IsOpen V) (hf : Good U V F)
    (he : ∀ z ∈ U, ∀ s ∈ V, F z s = G z s) : Good U V G := by
  refine ⟨fun s hs z hz => (hf.par s hs z hz).congr ?_,fun z hz s hs =>
    (hf.joint z hz s hs).congr ?_⟩
  · exact (hu.eventually_mem hz).mono (fun w hw => he w hw s hs)
  · rw [nhds_prod_eq]
    exact ((hu.eventually_mem hz).prod_mk (hv.eventually_mem hs)).mono
      fun p hp => he _ hp.1 _ hp.2

theorem Jets.lowered (h : Jets U V F) (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ U) :
    Jets U V (lower a F) := by
  refine ⟨fun j => congr hu hv ((h.good j).lowered hu hv ha)
    (fun _ hz _ hs => (h.jet_slope hu hv ha j hz hs).symm),fun j z hz s hs => ?_⟩
  rw [h.jet_slope hu hv ha (j+1) hz hs]
  exact (derivative hu hv ha (h.good j) (h.good (j+1)) (h.deriv j) hz hs).congr_of_eventuallyEq
    ((hv.eventually_mem hs).mono fun _ ht => h.jet_slope hu hv ha j hz ht)

end Cue.JetDivision
