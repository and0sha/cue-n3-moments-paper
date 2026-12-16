import Cue.SeriesLadder

/-! Reading off the degree-four coefficient on the positive ray. -/
noncomputable section
namespace Cue.StepTaylor
open SeriesGrowth Filter JetBase
open scoped Topology ContDiff

variable {a : ℕ → ℂ} {c : ℝ → ℂ}

theorem shift (h : Growth a) : Growth (fun n => a (n+4)) := by
  obtain ⟨C,R,hC,hR,hs⟩ := h
  refine ⟨C * R^4,R,by positivity,hR,fun n => ?_⟩
  rw [mul_assoc,← pow_add,add_comm]
  exact hs _

theorem fourth (hc : ContDiff ℝ ∞ c) (h : Growth a) (he : c =ᶠ[𝓝 0] value a 1) :
    iteratedDeriv 4 c 0 = 24 * a 4 := by
  let b := coeff a 0 4
  have hb : Growth b := h.jet 0 4
  have hv : Tendsto (iteratedDeriv 4 c) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 4 c 0)) :=
    ((contDiff_iff_iteratedDeriv.mp hc).1 4 le_top).continuousWithinAt.tendsto
  have hd := (shift hb).limit 1
  rw [show b (0+4) = 24 * a 4 by
    norm_num [b,coeff,falling,Finset.prod_range_succ]] at hd
  refine tendsto_nhds_unique hv (hd.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,SeriesJets.scaled h he 0 4,
    (hb.summable 1).filter_mono nhdsWithin_le_nhds] with t ht hs ht'
  have hp : (t:ℂ)^4 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  apply mul_left_cancel₀ hp
  have hs' : (t:ℂ)^4 * iteratedDeriv 4 c t = value b 1 t := by simpa [b] using hs
  rw [hs',value,value,← ht'.sum_add_tsum_nat_add 4]
  have hz : ∑ n ∈ Finset.range 4, b n * x 1 t ^ n = 0 := by
    norm_num [Finset.sum_range_succ,b,coeff,falling,Finset.prod_range_succ]
  rw [hz,zero_add,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [x,Complex.ofReal_one,one_mul,pow_add]
  ring

end Cue.StepTaylor
