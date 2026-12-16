import Cue.ResidueWindow

/-! # A connected Mellin domain avoiding both auxiliary pole lattices -/

noncomputable section
namespace Cue.ResidueAvoid

open Complex Set Cone ResidueWindow

variable {z k : ℂ} {b : ℝ}

/-- No local continuation data are required on the two removed lattices. -/
def window (k : ℂ) (b : ℝ) :=
  {w : ℂ | w ∈ region b ∧ (∀ n : ℤ, w ≠ n) ∧ ∀ n : ℤ, d w k ≠ n}

theorem strip (hk : -1 < k.re) (hb : b < 0) (hl : 0 < z.re)
    (hu : z.re < -2*k.re - 1) : z ∈ window k b := by
  refine ⟨hb.trans hl,?_,?_⟩
  · intro n he
    have hi := congrArg Complex.re he
    simp only [intCast_re] at hi
    have a : (0:ℝ) < n := by linarith
    have c : (n:ℝ) < 1 := by linarith
    have a' : (0:ℤ) < n := by exact_mod_cast a
    have c' : n < 1 := by exact_mod_cast c
    omega
  · intro n he
    have hi := congrArg Complex.re he
    norm_num [d] at hi
    have a : (-1:ℝ) < n := by linarith
    have c : (n:ℝ) < 0 := by linarith
    have a' : (-1:ℤ) < n := by exact_mod_cast a
    have c' : n < 0 := by exact_mod_cast c
    omega

theorem faces (hk : -1 < k.re) (hb : b < (w₄ k).re) (hn : Nonresonant k) :
    w₄ k ∈ window k b ∧ w₃ k ∈ window k b ∧ w₂ k ∈ window k b := by
  obtain ⟨_,p₄,p₃,p₂⟩ := faces_mem hk hb
  exact ⟨⟨p₄,fun n => (avoid_taylor hn n).1,fun n => (avoid_radial hn n).1⟩,
    ⟨p₃,fun n => (avoid_taylor hn n).2.1,fun n => (avoid_radial hn n).2.1⟩,
    ⟨p₂,fun n => (avoid_taylor hn n).2.2,fun n => (avoid_radial hn n).2.2⟩⟩

/-- A vertical line through the convergence strip meets every horizontal
line avoiding the two exceptional heights. This connected subset is
dense in the desired window, also for non-real k. -/
theorem connected (hk : -1 < k.re) (hb : b < 0) (hl : 0 < z.re)
    (hu : z.re < -2*k.re - 1) : IsPreconnected (window k b) := by
  let V := {w : ℂ | w.re = z.re}
  let U := V ∪ {w : ℂ | b < w.re ∧ w.im ≠ 0 ∧ w.im + 2*k.im ≠ 0}
  have hc : IsPreconnected V := (convex_hyperplane reLm.isLinear z.re).isPreconnected
  have hU : IsPreconnected U := by
    refine isPreconnected_of_forall z ?_
    intro x hx
    rcases hx with hx|⟨ha,hi,hi'⟩
    · exact ⟨V,subset_union_left,rfl,hx,hc⟩
    let H := region b ∩ {w : ℂ | w.im = x.im}
    have hh : IsPreconnected H := ((convex_halfSpace_gt reLm.isLinear b).inter
      (convex_hyperplane imLm.isLinear x.im)).isPreconnected
    have he : ((⟨z.re,x.im⟩ : ℂ)) ∈ V ∩ H := ⟨rfl,hb.trans hl,rfl⟩
    refine ⟨V ∪ H,Set.union_subset subset_union_left ?_,.inl rfl,
      .inr ⟨ha,rfl⟩,hc.union' ⟨_,he⟩ hh⟩
    intro w hw
    have h : w.im = x.im := hw.2
    exact .inr ⟨hw.1,h.symm ▸ hi,by rw [h]; exact hi'⟩
  apply hU.subset_closure
  · intro w hw
    rcases hw with h|⟨ha,h₁,h₂⟩
    · have he : w.re = z.re := h
      exact strip hk hb (he.symm ▸ hl) (he.symm ▸ hu)
    refine ⟨ha,?_,?_⟩
    · intro n hn
      exact h₁ (by rw [hn]; simp)
    · intro n hn
      apply h₂
      simpa [d] using congrArg Complex.im hn
  · intro w hw
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    have he : ∃ r : ℝ, 0 < r ∧ r < ε ∧ w.im+r ≠ 0 ∧ w.im+r+2*k.im ≠ 0 := by
      by_contra! he
      have h₁ := he (ε/2) (by linarith) (by linarith)
      have h₂ := he (ε/3) (by linarith) (by linarith)
      have h₃ := he (ε/4) (by linarith) (by linarith)
      by_cases a : w.im+ε/2 = 0
      · linarith [h₂ (by linarith), h₃ (by linarith)]
      · have h := h₁ a
        by_cases c : w.im+ε/3 = 0
        · linarith [h₃ (by linarith)]
        · linarith [h₂ c]
    obtain ⟨r,hr,hε',h₁,h₂⟩ := he
    refine ⟨w + (r:ℂ)*I, .inr ?_, ?_⟩
    · change b < (w + (r:ℂ)*I).re ∧ (w + (r:ℂ)*I).im ≠ 0 ∧ (w + (r:ℂ)*I).im + 2*k.im ≠ 0
      simp only [add_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,ofReal_re]
      exact ⟨hw.1,h₁,h₂⟩
    · rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_of_nonneg hr.le]
      exact hε'

end Cue.ResidueAvoid
