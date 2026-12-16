import Cue.SeriesLowerPair

/-! # Exterior lower bound in the pair sector

At k = -3/2 a moving pair gives a pointwise lower bound by a positive
multiple of t^(-1/2). The angular box has volume t^(3/2)/2. -/
noncomputable section
namespace Cue.SeriesLower
open Filter Set FirstBound FirstCenter SeriesLowerCore SeriesLowerBox SeriesLowerPair
open scoped Real Topology

private theorem scale {t : ℝ} (ht : 0 < t) :
    FirstCenter.C.re * ((2*Real.sqrt t-Real.sqrt t) *
      (t * ((1/2) * ((943*t)^(-(3:ℝ)) * (t/1024))))) =
    FirstCenter.C.re / (2*943^3*1024) * t^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,
    show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  have hp := Real.sqrt_pos.mpr ht
  field_simp
  rw [Real.sq_sqrt ht.le]; ring

theorem pair : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, C * t^(-(1/2:ℝ)) ≤
    (Physical.original (-3/2) (1+t)).re := by
  refine ⟨FirstCenter.C.re / (2*943^3*1024), div_pos c_pos (by norm_num),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/25 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1/25 at ht'
  have hs : 5 * Real.sqrt t ≤ 1 := by nlinarith [Real.sq_sqrt ht.le]
  have hl := small ht hs
  obtain ⟨h,hh,hht,he⟩ := radius ht
  rw [← scale ht,show (-3/2:ℂ) = ((-3/2:ℝ):ℂ) by push_cast;rfl]
  refine box (c := fun x => -x) (d := fun x => -x+t) (e := fun _ _ => 1)
    (f := fun _ _ => 3/2) hh he ?_ ?_ ?_ ?_
  · exact ⟨by linarith [Real.two_le_pi],by linarith,by linarith [Real.two_le_pi]⟩
  · intro x hx
    exact ⟨by linarith [hx.2,Real.two_le_pi],by linarith,by linarith [hx.1,Real.two_le_pi],by ring⟩
  · intro x _ y _
    exact ⟨by linarith [Real.two_le_pi],by norm_num,by linarith [Real.two_le_pi],by norm_num⟩
  intro x hx y hy z hz
  rw [show 2 * (-3/2:ℝ) = -3 by norm_num]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (d_pos hh _) (upper ht hh hht hs hx hy z) (by norm_num))
    (lower h ht hs hx hy hz) (by positivity) (by positivity)

end Cue.SeriesLower
