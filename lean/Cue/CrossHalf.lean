import Cue.CrossPair
import Cue.CrossNatPole

/-! # Collision of w₃ with the second translate of w₂ at -1/2 -/
noncomputable section
namespace Cue.CrossHalf
open Filter Metric EdgeFactors EdgeResidue PrincipalPart Cone Complex
open ResidueParameter EdgeData
open scoped Topology Real

def a : ℂ := -1/2

def Pair := ∀ z ∈ domain, amplitude true .pair z = (-cot (π*z))*amplitude false .pair z

def P (z : ℂ) :=
  rest .radial z (w₃ z) * ind z (w₃ z+1) * (-rest .pair z (w₃ z+2)) *
    ind z (w₃ z+3) * ind z (w₃ z+4)

theorem denominator (z : ℂ) :
    tailProd .radial 4 z (w₃ z) = (z-a)*P z := by
  simp only [tailProd,CommonDen.denom,Finset.prod_range_succ,Finset.prod_range_zero,
    Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat]
  rw [show w₃ z+1+1 = w₃ z+2 by ring,show w₃ z+2+1 = w₃ z+3 by ring,
    show w₃ z+3+1 = w₃ z+4 by ring,factor .pair z (w₃ z+2),root,
    show w₃ z+2-w₂ z = -(z-a) by unfold w₃ w₂ a;ring,P]
  ring

theorem nonzero : P a ≠ 0 := by
  norm_num [P,a,rest,left,right,ind,c,w₂,w₃,w₄]

theorem analytic : AnalyticAt ℂ P a :=
  (show Differentiable ℂ P by
    unfold P rest
    simp only [left,right,c,ind,w₂,w₃,w₄]
    fun_prop).analyticAt _

theorem joint (i : Bool) :
    AnalyticAt ℂ (fun z => numerator i 4 z (w₂ z-2)) a := by
  have h : Differentiable ℂ (fun z => w₂ z-2-1) := by unfold w₂;fun_prop
  exact EdgeJoint.joint i (h.add_const (((4:ℕ)+1:ℕ):ℂ)) (EdgeParams.shifted i h (4+1)).1
    (by norm_num [a]) (by norm_num [a,w₂])

theorem equation (hp : Pair) {z : ℂ} (hz : z ∈ domain)
    (hn : 0 < (w₂ z-2).re+((4:ℕ):ℝ)) :
    numerator true 4 z (w₂ z-2) =
      (-cot (π*z))*numerator false 4 z (w₂ z-2) := by
  have hh := (SeriesLadder.criterion hz .pair _).mp (hp z hz) 2
  norm_num [root] at hh
  obtain ⟨g,hg,he⟩ := hh
  let D (w : ℂ) := CommonDen.denom (ind z) (4+1) (w-1)
  have hd : Differentiable ℂ D :=
    (CommonDen.entire _ (EdgeRec.entire z) _).comp (differentiable_id.sub_const 1)
  have ht : (fun w => numerator true 4 z w - (-cot (π*z))*numerator false 4 z w)
      =ᶠ[𝓝[≠] (w₂ z-2)] fun w => D w * g w := by
    filter_upwards [SeriesFactor.formula true hz.1 (n := 4) (by simpa using hn),
      SeriesFactor.formula false hz.1 (n := 4) (by simpa using hn),he] with w hl hr h
    unfold D
    rw [hl,hr,← h]
    ring
  have hd' : D (w₂ z-2) = 0 := by
    unfold D CommonDen.denom
    apply Finset.prod_eq_zero (i := 2) (by decide)
    rw [show w₂ z-2-1+↑(2:ℕ)+1 = w₂ z by push_cast;ring,factor .pair,root,sub_self,zero_mul]
  have h₀ : 0 < (w₂ z-2).re+((4:ℕ):ℝ) := by simpa
  have hc : ContinuousAt (fun w => numerator true 4 z w - (-cot (π*z))*numerator false 4 z w)
      (w₂ z-2) := (numerator_w true hz.1 h₀).continuousAt.sub
    (continuousAt_const.mul (numerator_w false hz.1 h₀).continuousAt)
  have h := ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((hd.continuous.continuousAt).mul hg.continuousAt)).mp ht).eq_of_nhds
  simpa only [Pi.mul_apply,hd',zero_mul,sub_eq_zero] using h

theorem vanish (hp : Pair) : numerator true 4 a (w₃ a) = 0 := by
  have hk : -1 < a.re := by norm_num [a]
  have hn : sin (π*a) ≠ 0 := by
    rw [show (π:ℂ)*a = -(π/2) by unfold a;ring,sin_neg,sin_pi_div_two]
    norm_num
  have hc : AnalyticAt ℂ (fun z => -cot (π*z)) a := by
    simp_rw [cot_eq_cos_div_sin]
    exact ((CrossPair.analytic_T a).div (CrossPair.analytic_S a) hn).neg
  have ht : ∀ᶠ z in 𝓝 a, 0 < (w₂ z-2).re+((4:ℕ):ℝ) :=
    (isOpen_lt continuous_const ((continuous_re.comp
      ((diff_root .pair).continuous.sub continuous_const)).add continuous_const)).mem_nhds
        (by norm_num [a,root,w₂])
  have he : (fun z => numerator true 4 z (w₂ z-2)) =ᶠ[𝓝[≠] a]
      (fun z => (-cot (π*z))*numerator false 4 z (w₂ z-2)) := by
    filter_upwards [CrossBasic.nearby hk,mem_nhdsWithin_of_mem_nhds ht] with z hz h
    exact equation hp hz h
  have h := (((joint true).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hc.continuousAt.mul (joint false).continuousAt)).mp he).eq_of_nhds
  rw [show w₃ a = w₂ a-2 by norm_num [w₃,w₂,a],h,Pi.mul_apply,
    show (π:ℂ)*a = -(π/2) by unfold a;ring,cot_eq_cos_div_sin,cos_neg,cos_pi_div_two]
  simp

def N (z : ℂ) := numerator true 4 z (root .radial z) -
    (2*cos (π*z))*numerator false 4 z (root .radial z)

theorem analytic_N (hk : -1 < a.re) (h : 0 < (root .radial a).re + ((4:ℕ):ℝ)) :
    AnalyticAt ℂ N a := by
  have h₁ : AnalyticAt ℂ (fun z => 2*cos (π*z)) a :=
    analyticAt_const.mul (CrossPair.analytic_T a)
  exact (numerator_k true hk h).sub (h₁.mul (numerator_k false hk h))

theorem N_zero (hp : Pair) : N a = 0 := by
  rw [N,root,vanish hp,show (π:ℂ)*a = -(π/2) by unfold a;ring,cos_neg,cos_pi_div_two]
  ring

theorem equal (z : ℂ) :
    answer true .radial 4 z - (2*cos (π*z))*answer false .radial 4 z =
    N z / ((z-a)*P z) := by
  unfold answer N
  rw [root,denominator,sub_div,mul_div_assoc]

theorem regular (hp : Pair) :
    Regular a (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) := by
  have hk : -1 < a.re := by norm_num [a]
  have h : 0 < (root .radial a).re + ((4:ℕ):ℝ) := by norm_num [a,root,w₃]
  have hN := analytic_N hk h
  have h0 := N_zero hp
  refine ⟨_,(SeriesStrip.next hN).div analytic nonzero,?_⟩
  have hs : ∀ᶠ z in 𝓝 a, 0 < (root .radial z).re + ((4:ℕ):ℝ) :=
    (isOpen_lt continuous_const ((continuous_re.comp
      (diff_root .radial).continuous).add continuous_const)).mem_nhds h
  filter_upwards [CrossBasic.nearby hk,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hs]
    with z hz hn' hn
  rw [amp_eq true hz.1 hn (EdgeFactors.nonzero .radial 4 hz),
    amp_eq false hz.1 hn (EdgeFactors.nonzero .radial 4 hz),equal,Pi.div_apply]
  rw [← SeriesStrip.peel h0 z,mul_div_mul_left _ _ (sub_ne_zero.mpr (show z ≠ a from hn'))]

end Cue.CrossHalf
