import Cue.CrossThird
import Cue.CrossHalf

/-! # Removability of the radial discrepancy throughout the basic strip -/
noncomputable section
namespace Cue.CrossStrip
open Complex Filter Cone EdgeFactors EdgeResidue PrincipalPart
open scoped Topology Real

variable {k : ℂ}

theorem zero :
    Regular 0 (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) := by
  have h (i : Bool) : Regular 0 (amplitude i .radial) := by simpa using CrossNatPole.nat i 0
  obtain ⟨g,hg,he⟩ := h true
  obtain ⟨f,hf,he'⟩ := h false
  refine ⟨fun z => g z - (2*cos (π*z))*f z, hg.sub
    ((analyticAt_const.mul (CrossPair.analytic_T 0)).mul hf),?_⟩
  filter_upwards [he,he'] with z hz hz'
  rw [hz,hz']

theorem regular (hp : CrossHalf.Pair) (hk : -1 < k.re) (hk' : k.re ≤ 0) :
    Regular k (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) := by
  by_cases hc : CrossRows.Clean k
  · by_cases hn : ∀ n : ℕ, w₃ k + n ≠ 0
    · exact ⟨_,(CrossRows.regular hk hc hn true).sub
        ((analyticAt_const.mul (CrossPair.analytic_T k)).mul
          (CrossRows.regular hk hc hn false)),EventuallyEq.rfl⟩
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    have h := congrArg Complex.re hj
    norm_num [w₃] at h
    have h₁ : 2 < j := by exact_mod_cast (show (2:ℝ) < j by linarith)
    have h₂ : j ≤ 5 := by exact_mod_cast (show (j:ℝ) ≤ 5 by linarith)
    by_cases h₃ : j = 5
    · subst j
      have h₄ : k = 0 := by unfold w₃ at hj;push_cast at hj;linear_combination -hj / 3
      subst k
      exact zero
    exact CrossThird.third hk hc (eq_neg_of_add_eq_zero_left hj) (by omega)
  unfold CrossRows.Clean at hc
  push Not at hc
  obtain ⟨m,hm⟩ := hc
  have h := congrArg Complex.re hm
  norm_num [w₂,w₃] at h
  have h₁ : 1 < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
  have h₂ : m < 3 := by exact_mod_cast (show (m:ℝ) < 3 by linarith)
  have h₃ : m = 2 := by omega
  subst m
  have h₄ : k = CrossHalf.a := by
    unfold CrossHalf.a
    unfold w₂ w₃ at hm
    push_cast at hm
    linear_combination -hm
  subst k
  exact CrossHalf.regular hp

end Cue.CrossStrip
