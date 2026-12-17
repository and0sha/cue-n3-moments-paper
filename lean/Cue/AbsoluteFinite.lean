import Cue.AbsoluteDouble
import Cue.AbsoluteLaurent

/-! # Finite terms of the three leading logarithmic transitions

The first two are closed logarithmic expressions. The last is a series of
increments of the original moment with an eventually geometric bound. -/
noncomputable section
namespace Cue.AbsoluteFinite
open Complex Filter AbsoluteValues AbsoluteDecay AbsoluteTelescope AbsoluteLaurent
open Cone EdgeFactors AbsoluteTransitions
open scoped Topology

def L₄ := b * ((Real.log 8:ℂ) - 103/60)
def L₃ := c * ((Real.log (128/9):ℂ) - 4/3)

theorem four : AbsoluteLog.AtConstant (-4) 7 b L₄ := by
  obtain ⟨U,hu,h₁,eu,du⟩ := AbsoluteLaurent.triple
  obtain ⟨V,hv,h₂,ev,dv⟩ := radial_left
  refine ⟨1,zero_lt_one,AbsoluteLog.specified ?_⟩
  have hL : L₄ = deriv U (-4) + deriv V (-4) := by
    rw [du,dv,L₄,← AbsoluteLaurent.four]
    ring
  simp only [hL,one_mul]
  refine AbsoluteCoalesce.specified (by norm_num) hu hv h₁ h₂ eu ev
    (by norm_num [root,w₄]) (by norm_num [root,w₃]) (slope₄ _) (slope₃ _) (by norm_num) ?_
  filter_upwards [around (show -33/8 < (-4:ℂ).re ∧ (-4:ℂ).re < -31/8 by norm_num)]
    with k hk
  exact AbsoluteEdges.four hk.1 hk.2

theorem halves : AbsoluteLog.AtConstant (-5/2) (5/2) c L₃ := by
  obtain ⟨U,hu,h₁,eu,du⟩ := radial_right
  obtain ⟨V,hv,h₂,ev,dv⟩ := AbsoluteLaurent.pair
  refine ⟨1,zero_lt_one,AbsoluteLog.specified ?_⟩
  have hL : L₃ = deriv U (-5/2) + deriv V (-5/2) := by
    rw [du,dv,L₃,← AbsoluteLaurent.halves]
    ring
  simp only [hL,one_mul]
  refine AbsoluteCoalesce.specified (by norm_num) hu hv h₁ h₂ eu ev
    (by norm_num [root,w₃]) (by norm_num [root,w₂]) (slope₃ _) (slope₂ _) (by norm_num) ?_
  filter_upwards [around (show -21/8 < (-5/2:ℂ).re ∧ (-5/2:ℂ).re < -19/8 by norm_num)]
    with k hk
  exact AbsoluteEdges.halves hk.1 hk.2

def sample (n : ℕ) : ℂ := M n (-5/4) - AbsoluteQuarter.d * (n:ℂ)
def increment (n : ℕ) : ℂ := sample (n+1) - sample n
def L₂ := sample 0 + ∑' n : ℕ, increment n

theorem bound : ∀ᶠ n : ℕ in atTop, ‖increment n‖ ≤ (rate 1)^n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (increments 1)] with n hn
  have he : increment n = (M ((n:ℝ)+1) (-5/4) - M n (-5/4)) - AbsoluteQuarter.d*(1:ℝ) := by
    simp only [increment,sample,Nat.cast_succ,ofReal_one]
    ring
  have h := geometric 0 n
  rw [zero_add,show rate 0 = 1 by simp [rate],one_mul] at h
  rwa [he,← h]

theorem absolute : Summable (fun n => ‖increment n‖) := by
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (Real.exp_pos _).le ratio) ?_
  rw [Nat.cofinite_eq_atTop]
  simpa only [norm_norm] using bound

theorem telescopes (n : ℕ) :
    sample 0 + ∑ i ∈ Finset.range n, increment i = sample n := by
  rw [show (∑ i ∈ Finset.range n, increment i) = sample n - sample 0 from
    Finset.sum_range_sub sample n]
  abel

theorem limit : Tendsto sample atTop (𝓝 L₂) := by
  simpa only [telescopes] using (absolute.of_norm.hasSum.tendsto_sum_nat.const_add (sample 0))

theorem estimate : ∀ᶠ x in atTop,
    ‖M x (-5/4) - (AbsoluteQuarter.d*x + L₂)‖ ≤ rate x / (1 - rate 1) := by
  obtain ⟨L,hL⟩ := AbsoluteTransitions.quarter
  have h : Tendsto sample atTop (𝓝 L) := by
    rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (show Tendsto (fun n : ℕ => rate (n:ℝ) / (1-rate 1)) atTop (𝓝 0) by
        simpa only [Function.comp_def,zero_div] using
          (AbsoluteTelescope.limit.comp tendsto_natCast_atTop_atTop).div_const (1-rate 1))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hL] with n hn
    simpa only [sample,ofReal_natCast,sub_sub] using hn
  rwa [tendsto_nhds_unique limit h]

theorem quarter : AbsoluteLog.AtConstant (-5/4) 0 AbsoluteQuarter.d L₂ := by
  refine ⟨_,inv_pos.mpr (sub_pos.mpr ratio),AbsoluteLog.specified ?_⟩
  simpa only [neg_zero,w_zero,one_mul,div_eq_inv_mul] using estimate

theorem error : ∀ᶠ n : ℕ in atTop,
    ‖sample 0 + (∑ i ∈ Finset.range n, increment i) - L₂‖ ≤
      (rate 1)^n / (1-rate 1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually estimate] with n hn
  have h := geometric 0 n
  rw [zero_add,show rate 0 = 1 by simp [rate],one_mul] at h
  rw [telescopes,← h]
  simpa only [sample,ofReal_natCast,sub_sub] using hn

theorem all_three :
    AbsoluteDouble.AtConstant (-4) 7 b L₄ ∧
    AbsoluteDouble.AtConstant (-5/2) (5/2) c L₃ ∧
    AbsoluteDouble.AtConstant (-5/4) 0 AbsoluteQuarter.d L₂ :=
  ⟨AbsoluteDouble.specified nz_b four,AbsoluteDouble.specified nz_c halves,
    AbsoluteDouble.specified AbsoluteQuarter.nz quarter⟩

end Cue.AbsoluteFinite
