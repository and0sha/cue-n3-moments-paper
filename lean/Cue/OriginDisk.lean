import Cue.OriginMajorant
import Mathlib.Analysis.Complex.AbsMax

/-! # Transfer from large circles to every compact set of parameters -/
noncomputable section
namespace Cue.OriginDisk
open Complex Set Metric OriginNormal OriginRecurrence OriginMajorant

theorem maximum {F : ℂ → ℂ} {T M : ℝ} (hT : 0 < T) (hf : Differentiable ℂ F)
    (h : ∀ k ∈ sphere (0:ℂ) T, ‖F k‖ ≤ M) {k : ℂ} (hk : ‖k‖ ≤ T) : ‖F k‖ ≤ M := by
  apply norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0:ℂ) T) isBounded_ball hf.diffContOnCl
  · rwa [frontier_ball _ hT.ne']
  · rwa [closure_ball _ hT.ne',mem_closedBall,dist_zero_right]

theorem uniform {q : ℝ} (hq : 0 < q) (hq' : q < 1/3) (L : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (k : ℂ), ‖k‖ ≤ L → ∀ n : ℕ, ‖A k n‖ * q^n ≤ M := by
  obtain ⟨R,hr,hR⟩ := exists_between hq'
  obtain ⟨T,C,hL,hT,hc⟩ := circle (hq.trans hr) hR L
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (12 * C * (1-q/R)⁻¹))
  let f (n : ℕ) (z : ℂ) := A z n * (q:ℂ)^n
  have hd (n : ℕ) : Differentiable ℂ (f n) :=
    fun k => ((entire k n).mul (analyticAt_const (v := (q:ℂ)^n))).differentiableAt
  have he (z : ℂ) (n : ℕ) : ‖f n z‖ = ‖A z n‖ * q^n := by
    unfold f
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hq]
  obtain ⟨M,hM,hu⟩ := bound (isCompact_sphere (0:ℂ) T) f
    (fun j => (hd j).continuous.continuousOn) N
  refine ⟨M,hM,fun k hk n => ?_⟩
  rw [← he]
  refine maximum hT (hd n) ?_ (hk.trans hL.le)
  intro z hz
  rw [he]
  apply apply_bound (hc _ hz) hq hr hN (zero_le_one.trans hM) _ n
  intro m hm
  rw [← he]
  exact hu m hm z hz

end Cue.OriginDisk
