import Mathlib.Analysis.Complex.Liouville

/-! # Extending a periodic half-plane function
The extension is locally a fixed integer translate, including across
the artificial cuts used to choose a representative. -/
noncomputable section
namespace Cue.VerticalPeriod
open Filter Set Function
open scoped Topology

variable {F : ℂ → ℂ}

theorem translate (hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z)
    {z : ℂ} (hz : 0 < z.re) (n : ℕ) : F (z+n) = F z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,hp,ih]
    simpa only [Complex.add_re,Complex.natCast_re] using
      (add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg (α := ℝ) n))

theorem choice (z : ℂ) : ∃ n : ℕ, 0 < (z+n).re := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-z.re)
  exact ⟨n,by rw [Complex.add_re,Complex.natCast_re]; linarith⟩

def ext (F : ℂ → ℂ) (z : ℂ) := F (z+(choice z).choose)

theorem eventual (hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z)
    (z : ℂ) (n : ℕ) (hn : 0 < (z+n).re) : ext F z = F (z+n) := by
  have h := translate hp (choice z).choose_spec n
  rw [add_right_comm] at h
  exact h.symm.trans (translate hp hn (choice z).choose)

theorem extend (ha : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z) :
    Differentiable ℂ (ext F) ∧ Periodic (ext F) 1 ∧
      ∀ z : ℂ, 0 < z.re → ext F z = F z := by
  refine ⟨?_,?_,fun z hz => translate hp hz _⟩
  · intro z
    obtain ⟨n,hn⟩ := choice z
    have he : ext F =ᶠ[𝓝 z] (fun w => F (w+n)) := by
      have hm : Continuous (fun w : ℂ => (w+n).re) :=
        Complex.continuous_re.comp (continuous_id.add continuous_const)
      filter_upwards [hm.continuousAt.eventually (lt_mem_nhds hn)] with w hw
      exact eventual hp w n hw
    exact ((ha _ hn).differentiableAt.comp z (f := fun w : ℂ => w+n)
      (differentiableAt_id.add_const _)).congr_of_eventuallyEq he
  · intro z
    obtain ⟨n,hn⟩ := choice z
    have hh : 0 < (z+1+n).re := by
      simp only [Complex.add_re,Complex.one_re,Complex.natCast_re] at hn ⊢
      linarith
    rw [eventual hp (z+1) n hh,eventual hp z n hn,add_right_comm,hp _ hn]

theorem strip (hp : Periodic F 1) (z : ℂ) :
    ∃ w : ℂ, F w = F z ∧ w.im = z.im ∧ 1 ≤ w.re ∧ w.re ≤ 2 := by
  let n := ⌊z.re-1⌋
  refine ⟨z - (n:ℂ)*1,hp.sub_int_mul_eq n,by simp,?_⟩
  have hl : (n:ℝ) ≤ z.re-1 := Int.floor_le _
  have hu : z.re-1 < (n:ℝ)+1 := Int.lt_floor_add_one _
  simp only [mul_one,Complex.sub_re,Complex.intCast_re]
  constructor <;> linarith

theorem bound (hd : Differentiable ℂ F) (hp : Periodic F 1)
    {C : ℝ} {N : ℕ} (hc : 0 ≤ C)
    (hg : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| → ‖F z‖ ≤ C*(1+|z.im|)^N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖F z‖ ≤ D*(1+‖z‖)^N := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) 3).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max C D,hc.trans (le_max_left _ _),fun z => ?_⟩
  obtain ⟨w,he,hi,h₁,h₂⟩ := strip hp z
  rw [← he]
  by_cases h : 1 ≤ |w.im|
  · apply (hg w h₁ h₂ h).trans
    rw [hi]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (Complex.abs_im_le_norm z) _) _) (by positivity)
        (hc.trans (le_max_left _ _))
  · have hw : w ∈ Metric.closedBall (0:ℂ) 3 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      apply (Complex.norm_le_abs_re_add_abs_im w).trans
      rw [abs_of_pos (show 0 < w.re by linarith)]
      linarith
    exact (hD _ hw).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (hc.trans (le_max_left _ _))
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))))

end Cue.VerticalPeriod
