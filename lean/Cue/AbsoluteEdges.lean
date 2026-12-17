import Cue.AbsoluteDecay

/-! # Pointwise estimates on a punctured disk around each transition -/
noncomputable section
namespace Cue.AbsoluteEdges
open Complex Filter Set Cone EdgeFactors Frobenius ExteriorGerm CompleteAbsolute AbsoluteDecay
open scoped Topology ContDiff
variable {k p : ℂ}

def branch (f : Face) (p k : ℂ) (x : ℝ) := W (root f k-p) x * exterior f k

theorem modes {e : Expansion} (h : Matches k e) (p : ℂ) :
    ∀ᶠ x in atTop, W (-p) x * M x k =
      W (-p) x * e.F₀ (t x) + W (w₄ k-p) x * e.F₄ (t x) +
      W (w₃ k-p) x * e.F₃ (t x) + W (w₂ k-p) x * e.F₂ (t x) := by
  filter_upwards [small_t.eventually h,
    (small_t.mono_right nhdsWithin_le_nhds).eventually_lt_const zero_lt_one] with x he hx
  have ht : t x ∈ Ioc (0:ℝ) 1 := ⟨positive _,hx.le⟩
  simp only [M,he,Expansion.physical,mode,indicator_of_mem ht,w_power,w_zero,
    one_mul,mul_add,← mul_assoc,w_mul]
  simp only [sub_eq_add_neg,add_comm (-p)]

theorem four (hk : Nonresonant k) (hr : -33/8 < k.re ∧ k.re < -31/8) :
    Small (fun x => W (-7) x * M x k -
      (branch .triple 7 k x + branch .radial 7 k x)) := by
  obtain ⟨e,he⟩ : ∃ e, Matches k e := by
    obtain ⟨_,_,_,_,h⟩ := realize hk
    exact ⟨_,h⟩
  obtain ⟨h₄,h₃,_⟩ := ExteriorFinal.unique hk he
  have h := (((slow (a := -7) (by norm_num) e.h₀).add
    (correction (a := w₄ k-7) (by norm_num [w₄];linarith) e.h₄)).add
    (correction (a := w₃ k-7) (by norm_num [w₃];linarith) e.h₃)).add
    (slow (a := w₂ k-7) (by norm_num [w₂];linarith) e.h₂)
  apply h.congr
  filter_upwards [modes he 7] with x hx
  simp only [branch,root,exterior,hx,h₄,h₃]
  ring

theorem halves (hk : Nonresonant k) (hr : -21/8 < k.re ∧ k.re < -19/8) :
    Small (fun x => W (-(5/2)) x * M x k -
      (branch .radial (5/2) k x + branch .pair (5/2) k x)) := by
  obtain ⟨e,he⟩ : ∃ e, Matches k e := by
    obtain ⟨_,_,_,_,h⟩ := realize hk
    exact ⟨_,h⟩
  obtain ⟨_,h₃,h₂⟩ := ExteriorFinal.unique hk he
  have h := (((slow (a := -(5/2)) (by norm_num) e.h₀).add
    (slow (a := w₄ k-5/2) (by norm_num [w₄];linarith) e.h₄)).add
    (correction (a := w₃ k-5/2) (by norm_num [w₃];linarith) e.h₃)).add
    (correction (a := w₂ k-5/2) (by norm_num [w₂];linarith) e.h₂)
  apply h.congr
  filter_upwards [modes he (5/2)] with x hx
  simp only [branch,root,exterior,hx,h₃,h₂]
  ring

theorem quarter (hk : Nonresonant k) (hr : -11/8 < k.re ∧ k.re < -9/8) :
    ∃ L : ℂ, Small (fun x => M x k - (L + branch .pair 0 k x)) := by
  obtain ⟨e,he⟩ : ∃ e, Matches k e := by
    obtain ⟨_,_,_,_,h⟩ := realize hk
    exact ⟨_,h⟩
  obtain ⟨_,_,h₂⟩ := ExteriorFinal.unique hk he
  have h := (((correction (a := 0) (by norm_num) e.h₀).add
    (slow (a := w₄ k) (by norm_num [w₄];linarith) e.h₄)).add
    (slow (a := w₃ k) (by norm_num [w₃];linarith) e.h₃)).add
    (correction (a := w₂ k) (by norm_num [w₂];linarith) e.h₂)
  refine ⟨e.F₀ 0,h.congr ?_⟩
  filter_upwards [modes he 0] with x hx
  simp only [neg_zero,w_zero,one_mul,sub_zero] at hx
  simp only [branch,root,exterior,hx,h₂,sub_zero,w_zero,one_mul]
  ring

theorem increment (u : ℝ) (hk : Nonresonant k) (hr : -11/8 < k.re ∧ k.re < -9/8) :
    Small (fun x => (M (x+u) k - M x k) -
      (branch .pair 0 k (x+u) - branch .pair 0 k x)) := by
  obtain ⟨L,h⟩ := quarter hk hr
  exact ((h.shift u).sub h).congr (Eventually.of_forall fun x => by ring)

end Cue.AbsoluteEdges
