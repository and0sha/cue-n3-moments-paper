import Cue.WallPair

/-! # Exact densities in the two angular charts
These formulas keep the unfrozen amplitudes and apply to arbitrary
complex powers. The small pair cutoff removes the apparent pole at
the third eigenangle. -/
noncomputable section
namespace Cue.WallDensities
open MeasureTheory Filter Set Torus Physical WallCut WallCenter
open WallSmooth hiding gap
open ZeroLocus hiding B D weight kernel
open WallPairLine WallPairFold PairWeight
open PairChart hiding gap
open CayleyWeyl hiding gap
open scoped Topology Real

def den3 (u v w : ℝ) := (1+u^2)*(1+v^2)*(1+w^2)
def triple (h : ℝ) (k : ℂ) (s u v w : ℝ) :=
  let r := Real.sqrt s
  let d := den3 u v w
  let p := Q ((r-1)/(r+1)) (u+v+w) (u*v+u*w+v*w) (u*v*w)
  (((r+1)^4 * ‖p‖^2 / d : ℝ) : ℂ)^k *
    ((512 * ((u-v)*(u-w)*(v-w))^2 / d^3 : ℝ) : ℂ) *
    (WallCut.triple h (θ u, θ v, θ w):ℂ)

theorem triple_eq (h : ℝ) (k : ℂ) (s u v w : ℝ) :
    WallCayley.chart h k s (u,v,w) = triple h k s u v w := by
  have hd : den3 u v w ≠ 0 := by unfold den3;positivity
  have hb := (eq_div_iff hd).mpr (derivative_sq (Real.sqrt s) u v w (by positivity))
  have hv := (eq_div_iff (pow_ne_zero 2 hd)).mpr (CayleyWeyl.density u v w)
  have hj : WallCayley.J (u,v,w) = 8 / den3 u v w := by
    simp only [WallCayley.J,WallCayley.j,den3]
    field_simp
    ring
  simp only [WallCayley.chart,hj,kernel,weight,WeylAE.B,WeylAE.D,coord,hb,hv,triple]
  rw [show (512 * ((u-v)*(u-w)*(v-w))^2 / den3 u v w ^ 3 : ℝ) =
      (8 / den3 u v w) * (64*((u-v)*(u-w)*(v-w))^2 / den3 u v w^2) by
      field_simp;ring]
  rw [Complex.ofReal_mul (8 / den3 u v w)]
  ac_rfl

def window (h a t γ : ℝ) :=
  (arc ×ˢ arc).indicator (fun p => (WallCut.pair h (p.1,p.2,γ):ℂ)) (a+t,a-t)

theorem even_window (h a t γ : ℝ) : window h a (-t) γ = window h a t γ := by
  unfold window
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  by_cases hm : a - t ∈ arc ∧ a + t ∈ arc
  · simp only [indicator_of_mem (show (a-t,a+t) ∈ arc ×ˢ arc from hm),
      indicator_of_mem (show (a+t,a-t) ∈ arc ×ˢ arc from hm.symm),WallCut.pair]
    rw [mul_comm (bump _ (a-t))]
  · rw [indicator_of_notMem (show (a-t,a+t) ∉ arc ×ˢ arc from hm),
      indicator_of_notMem (show (a+t,a-t) ∉ arc ×ˢ arc from fun hh => hm (And.symm hh))]

theorem window_sep {h a t γ : ℝ} (hh : 0 < h) (hw : window h a t γ ≠ 0) (s : ℝ) :
    (Real.sqrt s:ℂ) ≠ unit γ := by
  have hn : WallCut.pair h (angles a t γ) ≠ 0 := by
    intro he
    apply hw
    by_cases hm : (a+t,a-t) ∈ arc ×ˢ arc
    · rw [window,indicator_of_mem hm]
      exact Complex.ofReal_eq_zero.mpr he
    · rw [window,indicator_of_notMem hm]
  have hpos : 0 < chord γ := lt_trans hh (pair_support hh hn).2.2
  intro he
  have e := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),unit_norm] at e
  rw [e,Complex.ofReal_one] at he
  simp [chord,← he] at hpos

theorem branch_eq (h : ℝ) (k : ℂ) (s γ t z : ℝ) :
    branch (WallPair.slice h k s γ) γ t z =
      let a := PairSmooth.center γ z (q t)
      PairWeight.density k (Real.sqrt s) a t γ * window h a t γ := by
  by_cases hm : (PairSmooth.center γ z (q t)+t,PairSmooth.center γ z (q t)-t) ∈ arc ×ˢ arc
  · simp only [branch,WallPair.slice,window,indicator_of_mem hm]
    rfl
  · simp only [branch,WallPair.slice,window,indicator_of_notMem hm,mul_zero]

def pair (h : ℝ) (k : ℂ) (s γ Q z : ℝ) :=
  let t := gap Q
  let a := PairSmooth.center γ z Q
  let r := Real.sqrt s
  ((coeff * Real.sqrt Q : ℝ) : ℂ) * amplitude k r a t γ *
      ((‖raw r a t γ‖^2:ℝ):ℂ)^k * window h a t γ

theorem pair_eq {h Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) (k : ℂ) (s γ z : ℝ) :
    WallPair.chart h k s γ Q z = pair h k s γ Q z := by
  have hq : q (gap Q) = Q := by
    rw [q,gap,Real.sq_sqrt (by positivity)]
    ring
  have ht : 0 < gap Q := by unfold gap;positivity
  have hq' : q (-gap Q) = Q := by simpa only [q,neg_sq] using hq
  simp only [WallPair.chart,folded,branch_eq,hq,hq',even_window,pair,← add_mul]
  by_cases hw : window h (PairSmooth.center γ z Q) (gap Q) γ = 0
  · simp [hw]
  have he := transformed (window_sep hh hw s) (PairSmooth.center γ z Q) ht k
  rw [hq] at he
  rw [← he]
  ring

end Cue.WallDensities
