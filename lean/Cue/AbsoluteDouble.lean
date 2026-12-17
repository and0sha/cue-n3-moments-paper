import Cue.AbsoluteLogModel

/-! # The three double poles of the physical Mellin transform

The same L occurs in the pointwise expansion and at order minus one
of the Laurent series. After subtraction the Mellin integral defining
the regular part converges absolutely on a larger half-plane. -/
noncomputable section
namespace Cue.AbsoluteDouble
open Complex Filter Set ResidueWindow AbsoluteLogModel ExteriorLaurent
open ResiduePhysical WeylCutoff
open scoped Topology

variable {k p d L w : ℂ}

def transform (k p d L w : ℂ) :=
  d/(w-p)^2 + L/(w-p) + mellin (remainder k p d L) w

theorem agreement (h : Tail (p.re-1/8) (remainder k p d L)) (hw : p.re < w.re) :
    HasMellin (physical false χ k) w (transform k p d L w) := by
  have hi := h.converges (show w ∈ region (p.re-1/8) from by change p.re-1/8 < w.re;linarith)
  have he := ExteriorMellin.add (AbsoluteLogModel.transform hw d L) (show
      HasMellin (remainder k p d L) w (mellin (remainder k p d L) w) from ⟨hi,rfl⟩)
  rw [show (fun t => model p d L t + remainder k p d L t) = physical false χ k by
    funext t;unfold remainder;ring] at he
  exact he

theorem meromorphic (h : Tail (p.re-1/8) (remainder k p d L)) :
    MeromorphicOn (transform k p d L) (region (p.re-1/8)) := by
  intro w hw
  have ha : AnalyticAt ℂ (fun z => z-p) w := analyticAt_id.sub analyticAt_const
  exact ((analyticAt_const.meromorphicAt.div (ha.pow 2).meromorphicAt).add
    (analyticAt_const.meromorphicAt.div ha.meromorphicAt)).add (h.analytic hw).meromorphicAt

theorem principal (h : Tail (p.re-1/8) (remainder k p d L)) (hd : d ≠ 0) :
    Leading p (transform k p d L) ⟨-2,d⟩ := by
  let G (w : ℂ) := d + L*(w-p) + (w-p)^2 * mellin (remainder k p d L) w
  have hp : p ∈ region (p.re-1/8) := by change p.re-1/8 < p.re;linarith
  have ha : AnalyticAt ℂ (fun z => z-p) p := analyticAt_id.sub analyticAt_const
  have he : G p = d := by simp [G]
  refine ⟨G,(analyticAt_const.add (analyticAt_const.mul ha)).add
    ((ha.pow 2).mul (h.analytic hp)),he ▸ hd,he,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn := sub_ne_zero.mpr (show z ≠ p from hz)
  change transform k p d L z = (z-p)^(-2:ℤ) * G z
  rw [transform,zpow_neg,zpow_ofNat]
  unfold G
  field_simp

def AtConstant (k p d L : ℂ) : Prop :=
  d ≠ 0 ∧ ∃ C : ℝ, 0 < C ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(t:ℂ)^p * Physical.original k (1+t) - (d*((-Real.log t:ℝ):ℂ) + L)‖ ≤
        C*t^(1/8:ℝ)) ∧
    (∀ w : ℂ, p.re < w.re → HasMellin (physical false χ k) w (transform k p d L w)) ∧
    (∀ w : ℂ, p.re-1/8 < w.re →
      MellinConvergent (remainder k p d L) w ∧ AnalyticAt ℂ (mellin (remainder k p d L)) w) ∧
    MeromorphicOn (transform k p d L) (region (p.re-1/8)) ∧
    meromorphicOrderAt (transform k p d L) p = ((-2:ℤ) : WithTop ℤ) ∧
    Tendsto (fun w => (w-p)^2 * transform k p d L w) (𝓝[≠] p) (𝓝 d)

theorem specified (hd : d ≠ 0) (h : AbsoluteLog.AtConstant k p d L) :
    AtConstant k p d L := by
  obtain ⟨C,hC,he⟩ := h
  have ht := AbsoluteLogModel.error he
  have hm := meromorphic ht
  have hp : p ∈ region (p.re-1/8) := by change p.re-1/8 < p.re;linarith
  have hr := principal ht hd
  refine ⟨hd,C,hC,he,fun _ hw => agreement ht hw,
    fun _ hw => ⟨ht.converges hw,ht.analytic hw⟩,hm,hr.order (hm p hp),?_⟩
  have hc : Tendsto (fun w => transform k p d L w / (w-p)^(-2:ℤ)) (𝓝[≠] p) (𝓝 d) :=
    hr.limit.2
  apply hc.congr'
  filter_upwards with w
  rw [zpow_neg,zpow_ofNat,div_inv_eq_mul,mul_comm]

def Statement (k p d : ℂ) : Prop := ∃ L : ℂ, AtConstant k p d L

theorem double (h : AbsoluteLog.Expansion k p d) : Statement k p d := by
  obtain ⟨hd,L,hL⟩ := h
  exact ⟨L,specified hd hL⟩

theorem all_three :
    Statement (-4) 7 AbsoluteValues.b ∧ Statement (-5/2) (5/2) AbsoluteValues.c ∧
      Statement (-5/4) 0 AbsoluteQuarter.d :=
  ⟨double AbsoluteLog.four,double AbsoluteLog.halves,double AbsoluteLog.quarter⟩

end Cue.AbsoluteDouble
