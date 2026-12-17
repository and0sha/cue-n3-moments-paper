import Cue.AbsoluteTransitions

/-! # Actual logarithmic asymptotics at the three leading transitions

The scale is the positive distance t = s - 1. At a transition,
coincident modes cannot be read as separate finite amplitudes.
Here their sum is evaluated through its first logarithm, with a
finite constant term and a power saving. -/
noncomputable section
namespace Cue.AbsoluteLog
open Complex Filter Set AbsoluteDecay AbsoluteTelescope AbsoluteGamma
open scoped Real Topology

def AtConstant (k p d L : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ‖(t:ℂ)^p * Physical.original k (1+t) - (d*((-Real.log t:ℝ):ℂ) + L)‖ ≤
       C*t^(1/8:ℝ)

def Expansion (k p d : ℂ) : Prop :=
  d ≠ 0 ∧ ∃ L : ℂ, AtConstant k p d L

variable {k p d : ℂ} {C : ℝ}

theorem log_limit : Tendsto (fun t => -Real.log t) (𝓝[>] 0) atTop :=
  tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero

theorem specified {L : ℂ}
    (h : ∀ᶠ x in atTop,
      ‖W (-p) x * M x k - (d*x + L)‖ ≤ C*rate x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(t:ℂ)^p * Physical.original k (1+t) - (d*((-Real.log t:ℝ):ℂ) + L)‖ ≤
        C*t^(1/8:ℝ) := by
  filter_upwards [self_mem_nhdsWithin,log_limit.eventually h] with t' ht hv
  have hp : 0 < t' := ht
  have he : t (-Real.log t') = t' := by rw [t,neg_neg,Real.exp_log hp]
  have hh : W (-p) (-Real.log t') = (t':ℂ)^p := by
    rw [← w_power,he,neg_neg]
  have hr : rate (-Real.log t') = t'^(1/8:ℝ) := by
    rw [rate,neg_neg,Real.rpow_def_of_pos hp]
    congr 1
    ring
  rwa [hh,M,he,hr] at hv

theorem change (hn : d ≠ 0) (hc : 0 < C)
    (h : ∃ L : ℂ, ∀ᶠ x in atTop,
      ‖W (-p) x * M x k - (d*x + L)‖ ≤ C*rate x) : Expansion k p d := by
  obtain ⟨L,hL⟩ := h
  exact ⟨hn,L,C,hc,specified hL⟩

theorem four : Expansion (-4) 7 AbsoluteValues.b := by
  apply change AbsoluteValues.nz_b zero_lt_one
  simpa only [one_mul] using AbsoluteTransitions.four

theorem halves : Expansion (-5/2) (5/2) AbsoluteValues.c := by
  apply change AbsoluteValues.nz_c zero_lt_one
  simpa only [one_mul] using AbsoluteTransitions.halves

theorem quarter : Expansion (-5/4) 0 AbsoluteQuarter.d := by
  apply change AbsoluteQuarter.nz (inv_pos.mpr (sub_pos.mpr ratio))
  simpa only [neg_zero,w_zero,one_mul,div_eq_inv_mul] using AbsoluteTransitions.quarter

theorem all_three :
    Expansion (-4) 7 (5*(Real.sqrt 3:ℂ)/(15552*π)) ∧
    Expansion (-5/2) (5/2) ((Real.sqrt 6:ℂ)/(216*(π:ℂ)^2)) ∧
    Expansion (-5/4) 0 (16*(Real.sqrt 3:ℂ)/(27*(π:ℂ)^2)) := by
  have h : (Real.sqrt 6:ℂ) = U*V := by
    rw [U,V,← ofReal_mul,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [h]
  exact ⟨four,halves,quarter⟩

theorem leading (h : Expansion k p d) :
    Tendsto (fun t : ℝ => (t:ℂ)^p * Physical.original k (1+t) / ((-Real.log t:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨_,L,C,_,he⟩ := h
  let A (t : ℝ) := (t:ℂ)^p * Physical.original k (1+t)
  let X (t : ℝ) := ((-Real.log t:ℝ):ℂ)
  have hi : Tendsto (fun t => (X t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_inv,ofReal_zero,X] using
      (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp log_limit)
  have hl : Tendsto (fun t => A t - (d*X t+L)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) he ?_
    have ht : Tendsto (fun t : ℝ => t^(1/8:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have ha := (Real.continuousAt_rpow_const (x := (0:ℝ))
        (q := (1/8:ℝ)) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at ha
      exact ha.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ht.const_mul C
  have hx := ((hl.add_const L).mul hi).add_const d
  rw [mul_zero,zero_add] at hx
  apply hx.congr'
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with t ht
  have hn : X t ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  change (A t - (d * X t + L) + L) * (X t)⁻¹ + d = A t / X t
  field_simp
  ring

end Cue.AbsoluteLog
