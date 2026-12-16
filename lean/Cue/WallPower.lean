import Cue.WallTrace

/-! # A two-point bound for a complex power on the open positive axis

Normalize by the input with the larger output norm. Differentiability
at one handles close ratios. For the rest the normalized difference
is at most two. Both orders of the inputs are allowed. -/
noncomputable section
namespace Cue.WallPower
open MeasureTheory Set Filter Metric Complex Asymptotics
open scoped Topology

variable {α : ℝ}

theorem normalized (k : ℂ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z^k‖ ≤ 1 → ‖z^k - 1‖ ≤ C * ‖z-1‖^α := by
  have hd : DifferentiableAt ℂ (fun z => z^k) (1:ℂ) :=
    differentiableAt_id.cpow_const (by simp)
  obtain ⟨M,hM,hm⟩ := hd.isBigO_sub.exists_pos
  have he : ∀ᶠ z : ℂ in 𝓝 1, ‖z^k - 1‖ ≤ M * ‖z-1‖ := by
    simpa only [one_cpow] using hm.bound
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (he.and (Metric.ball_mem_nhds (1:ℂ) zero_lt_one))
  let C := M + 2/δ^α
  have hδ' := Real.rpow_pos_of_pos hδ α
  refine ⟨C,by unfold C;positivity,?_⟩
  intro z hz
  by_cases hs : ‖z-1‖ < δ
  · obtain ⟨hl,hu⟩ := h (show z ∈ ball (1:ℂ) δ by rwa [mem_ball,dist_eq_norm])
    have hpow : ‖z-1‖ ≤ ‖z-1‖^α := by
      by_cases hx : ‖z-1‖ = 0
      · rw [hx,Real.zero_rpow ha.ne']
      rw [dist_eq_norm] at hu
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)) hu.le ha'
    exact hl.trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      hpow (norm_nonneg _) (by unfold C;positivity))
  have hl : ‖z^k-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  apply hl.trans
  calc
    2 = 2/δ^α * δ^α := (div_mul_cancel₀ _ hδ'.ne').symm
    _ ≤ C * ‖z-1‖^α := mul_le_mul (le_add_of_nonneg_left hM.le)
      (Real.rpow_le_rpow hδ.le (le_of_not_gt hs) ha.le) hδ'.le (by unfold C;positivity)

theorem estimate (k : ℂ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖(x:ℂ)^k - (y:ℂ)^k‖ ≤ C * |x-y|^α * (x^(k.re-α) + y^(k.re-α)) := by
  obtain ⟨C,hC,h⟩ := normalized k ha ha'
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hm : ‖(x:ℂ)^k‖ ≤ ‖(y:ℂ)^k‖) :
      ‖(x:ℂ)^k - (y:ℂ)^k‖ ≤ C * |x-y|^α * y^(k.re-α) := by
    have he : (x:ℂ)^k = ((x/y:ℝ):ℂ)^k * (y:ℂ)^k := by
      rw [← mul_cpow_ofReal_nonneg (div_pos hx hy).le hy.le,← ofReal_mul,div_mul_cancel₀ _ hy.ne']
    have hp : 0 < ‖(y:ℂ)^k‖ := by rw [norm_cpow_eq_rpow_re_of_pos hy];positivity
    have ht : ‖((x/y:ℝ):ℂ)^k‖ ≤ 1 := by
      rw [he,norm_mul] at hm
      exact le_of_mul_le_mul_right (by rwa [one_mul]) hp
    have hpow := mul_le_mul_of_nonneg_right (h _ ht) hp.le
    rw [← norm_mul,sub_mul,one_mul,← he,norm_cpow_eq_rpow_re_of_pos hy,
      ← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      show x/y - 1 = (x-y)/y by field_simp,
      abs_div,abs_of_pos hy,Real.div_rpow (abs_nonneg _) hy.le] at hpow
    rw [Real.rpow_sub hy]
    convert hpow using 1
    ring
  refine ⟨C,hC,?_⟩
  intro x y hx hy
  rcases le_total ‖(x:ℂ)^k‖ ‖(y:ℂ)^k‖ with hm | hm
  · exact (aux x y hx hy hm).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  · rw [norm_sub_rev,abs_sub_comm]
    exact (aux y x hy hx hm).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))

end Cue.WallPower
