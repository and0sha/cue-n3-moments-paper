import Cue.OrdBoundary
import Cue.OrdPrimitive

/-! # Holomorphic continuation of the integral identity

Integration by parts first gives the identity on the classical
differentiability half-plane. Its integral side is holomorphic
on the full strip of locally integrable moments. -/
noncomputable section
namespace Cue.OrdIdentity
open OrdBase OrdJet OrdBoundary OrdPrimitive OrdKernel OrdLift Filter Set Complex
open scoped Topology ContDiff

variable {k : ℂ} {s l b : ℝ} {U : Set ℂ}

def rhs (l : ℝ) := body l (dual l)
def coef (l : ℝ) (k : ℂ) (s : ℝ) := scale l s * q k 6 s

theorem start (hl : 0 < l) (hs : l < s) (hk : 3 < k.re) :
    rhs l k s = coef l k s * Physical.original k s := by
  have hp (x : ℝ) (hx : x ∈ uIcc l s) : 0 < x := by
    rw [uIcc_of_le hs.le] at hx
    exact hl.trans_le hx.1
  exact reconstruct (fun x hx => (OrdFinal.original (k := k) (hp x hx) (.inl hk)).1)
    (fun x hx => (OrdFinal.original (k := k) (hp x hx) (.inl hk)).2)

theorem analytic (hl : 0 < l) (hs : s ∈ Ioo l 1) (hk : -1 < k.re) :
    AnalyticAt ℂ (fun z => rhs l z s) k :=
  (boost (U := {z : ℂ | -1 < z.re}) (isOpen_lt continuous_const continuous_re)
    (fun _ h => h) hl (rect l) (n := 0) True.intro).par hk hs

theorem scale_ne (hs : l < s) : scale l s ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr (ofReal_injective.ne hs.ne')))

theorem recover (hp : 0 < s) (hs : s < 1) (h : Lift b s) : Good b s := by
  have hl := half_pos hp
  have hd := half_lt_self hp
  apply h
  refine ⟨fun k => rhs (s/2) k s / scale (s/2) s,fun _ hk =>
    (analytic hl ⟨hd,hs⟩ hk).div analyticAt_const (scale_ne hd),?_⟩
  intro k hk
  rw [div_eq_iff (scale_ne hd),start hl hd hk,coef]
  ring

theorem coef_jet (ho : IsOpen U) (n : ℕ) : Jet U l n (coef l) := by
  have hc : ContDiff ℝ ∞ (scale l) :=
    contDiff_const.mul ((ofRealCLM.contDiff.sub contDiff_const).pow 6)
  have h : Jet U l n (fun _ => scale l) := by
    simpa only [one_mul] using sep (U := U) (l := l) (differentiable_const (1:ℂ)) hc n
  exact h.mul ho (diagonal ho (coeff 6) n)

theorem extend (hb : -1 < b) (hb' : b < 0) (hl : 0 < l)
    (hs : s ∈ Ioo l 1) (hg : Good b s) (hk : b < k.re) :
    rhs l k s = coef l k s * Physical.original k s := by
  have ha : AnalyticOnNhd ℂ (fun z => rhs l z s) {z : ℂ | b < z.re} :=
    fun _ hz => analytic hl hs (hb.trans hz)
  have hc := coef_jet (U := {z : ℂ | b < z.re}) (l := l)
    (isOpen_lt continuous_const continuous_re) 0
  apply ha.eqOn_of_preconnected_of_eventuallyEq (g := fun z => coef l z s * Physical.original z s)
    (fun z hz => (hc.par hz hs).mul (hg z hz))
    (convex_halfSpace_gt reLm.isLinear b).isPreconnected
    (show b < (4:ℂ).re from hb'.trans (by norm_num)) _ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 3 < (4:ℂ).re by norm_num)] with z hz using start hl hs.1 hz

end Cue.OrdIdentity
