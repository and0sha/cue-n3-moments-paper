import Cue.AbsoluteJensen

/-! # Recover a finite constant from the increment asymptotic

Unit increments give a limit on each arithmetic progression. Allowing
an arbitrary fixed increment shows that these limits agree. The
threshold for the increment estimate need not be uniform in its step. -/
noncomputable section
namespace Cue.AbsoluteTelescope
open Filter
open scoped Topology

def rate (x : ℝ) := Real.exp (-x/8)

theorem limit : Tendsto rate atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simpa only [div_eq_inv_mul,neg_mul,mul_neg] using
    (tendsto_const_mul_atBot_of_neg (show -(8:ℝ)⁻¹ < 0 by norm_num)).mpr
      (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop)

theorem ratio : rate 1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem geometric (x : ℝ) (n : ℕ) : rate (x+n) = rate x * (rate 1)^n := by
  unfold rate
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem finish {F : ℝ → ℂ}
    (h : ∀ u : ℝ, ∀ᶠ x in atTop, ‖F (x+u) - F x‖ ≤ rate x) :
    ∃ L : ℂ, ∀ᶠ x in atTop, ‖F x - L‖ ≤ rate x / (1 - rate 1) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h 1)
  have hg (x : ℝ) (hx : a ≤ x) (n : ℕ) :
      dist (F (x+n)) (F (x+↑(n+1))) ≤ rate x * (rate 1)^n := by
    rw [Nat.cast_succ,← add_assoc,dist_comm,dist_eq_norm,← geometric]
    exact ha _ (hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (rate 1) (rate a) (f := fun n : ℕ => F (a+n)) ratio (hg a le_rfl))
  refine ⟨L,?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  have hd : Tendsto (fun y => F (y+(x-a)) - F y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (h _) limit
  have ht : Tendsto (fun n : ℕ => a+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => F (x+n)) atTop (𝓝 L) := by
    have hm := (hd.comp ht).add hL
    rw [zero_add] at hm
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,sub_add_cancel,show a+(n:ℝ)+(x-a) = x+n by ring]
  simpa only [Nat.cast_zero,add_zero,dist_eq_norm] using
    dist_le_of_le_geometric_of_tendsto₀ _ _ ratio (hg x hx) he

end Cue.AbsoluteTelescope
