import Cue.LimitJoint

/-! # The first exterior Mellin numerator vanishes identically at k = -1
The coefficient c(k) of the indicial polynomial has a simple zero.
Division after continuation removes this apparent pole. -/
noncomputable section
namespace Cue.LimitPole
open LimitWall LimitJoint EdgeData EdgeFactors EdgeResidue Cone EdgeMellin
open ResidueParameter Filter ResidueWindow Endpoint
open scoped Topology

variable {k : ℂ}

theorem finite (hk : near k) (hk' : -1 < k.re) {p : ℂ} (hp : -5/8 < p.re) :
    numerator false 0 k =ᶠ[𝓝[≠] p] fun w => ind k w * transform false k w := by
  have ha : AnalyticOnNhd ℂ (numerator false 0 k) (region (-5/8)) :=
    fun _ h => num_w hk h
  refine continue_on (connected_region (-5/8)) ha.meromorphicOn
    (fun w _ => ((EdgeRec.entire k).analyticAt w).meromorphicAt.mul
      (EdgeMellin.meromorphic false hk' w)) (z := 5) ?_ ?_ hp
  · change (-5:ℝ)/8 < (5:ℂ).re
    norm_num
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : (4:ℝ)<(5:ℂ).re))] with w hw
  have hh : 4 < w.re := hw
  rw [agreement false k (by linarith),← FirstTransfer.finite hk' hh 0]
  simp [CommonDen.denom]

theorem zero : numerator false 0 (-1) (w₂ (-1)) = 0 := by
  have ha : AnalyticOnNhd ℂ (numerator false 0 (-1)) (region (-5/8)) :=
    fun _ h => num_w center h
  apply ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) (connected_region _) (z₀ := 17)
    (by norm_num [region]) _ (by norm_num [region,w₂])
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : (16:ℝ)<(17:ℂ).re))] with w hw
  rw [← PositiveStrip.shift (by norm_num [FirstTransfer.strip]) (show 16 < w.re from hw) 0]
  simp [CommonDen.denom,ind,c]

theorem quotient (hk : near k) (hd : k ∈ domain) (hp : -5/8 < (w₂ k).re) :
    numerator false 0 k (w₂ k) = rest .pair k (w₂ k) * amplitude false .pair k := by
  obtain ⟨g,hg,he,hg'⟩ := residue false .pair hd
  have hh : AnalyticAt ℂ (rest .pair k) (w₂ k) := by
    apply Differentiable.analyticAt
    unfold rest
    fun_prop
  rw [← he]
  apply tendsto_nhds_unique ((num_w hk hp).continuousAt.continuousWithinAt
    (s := {w₂ k}ᶜ) |>.tendsto)
  apply (hh.continuousAt.mul hg.continuousAt).continuousWithinAt.tendsto.congr'
  filter_upwards [finite hk hd.1 hp,hg'] with w h h'
  rw [h,factor .pair,Pi.mul_apply,h']
  ring

def d (k : ℂ) :=
  2*(6912*(k+2)*(4*k+13)) * w₂ k*(w₂ k+1)*(w₂ k+2)*(w₂ k-w₃ k)*(w₂ k-w₄ k)

theorem extends_left :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-1) ∧
      ∀ᶠ k in 𝓝 (-1:ℂ), k ∈ domain → amplitude false .pair k = H k := by
  have hd : Differentiable ℂ d := by unfold d w₂ w₃ w₄;fun_prop
  have hn : d (-1) ≠ 0 := by norm_num [d,w₂,w₃,w₄]
  let N := fun z => numerator false 0 z (w₂ z)
  have hN : AnalyticAt ℂ N (-1) := num_k
  obtain ⟨_,hP⟩ := hN
  refine ⟨fun z => dslope N (-1) z / d z,
    hP.has_fpower_series_dslope_fslope.analyticAt.div (hd.analyticAt _) hn,?_⟩
  have hm : ∀ᶠ z in 𝓝 (-1:ℂ), near z :=
    Eventually.and ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds center.1)
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds center.2)
  have hp : ∀ᶠ z in 𝓝 (-1:ℂ), -5/8 < (w₂ z).re :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (diff_root .pair).continuous)).mem_nhds
        (show -5/8 < (root .pair (-1)).re by norm_num [root,w₂])
  filter_upwards [hm,hp,hd.continuous.continuousAt.eventually_ne hn] with z h h' hz hk
  have ne : z ≠ -1 := by intro he; have := hk.1;rw [he] at this;norm_num at this
  have he := sub_smul_dslope N (-1) z
  rw [smul_eq_mul,show N (-1) = 0 from zero,sub_zero,
    show N z = _ from quotient h hk h'] at he
  rw [eq_div_iff hz]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [he,rest,left,right,c,d]
  ring

end Cue.LimitPole
