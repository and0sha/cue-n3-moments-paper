import Cue.LastRows
import Cue.VerticalTransport

/-! # Triple discrepancy in the basic strip
The only possible double collisions are at the two quarter parameters
and zero. At the half parameter a single ordinary crossing remains. -/
noncomputable section
namespace Cue.LastStrip
open Complex Filter Metric EdgeFactors EdgeResidue Cone LimitPeriodic PrincipalPart
open scoped Topology

variable {k : ℂ}

theorem clean (hk : -1 < k.re) (hk' : k.re ≤ 0)
    (h₁ : k ≠ -1/4) (h₂ : k ≠ -3/4) (h₃ : k ≠ 0) (p : ℂ) :
    LastRows.One k (fun _ => p) := by
  constructor
  · intro m hm
    exfalso
    have h := congrArg Complex.re hm
    norm_num [w₂,w₄] at h
    have h₄ : 4 < m := by exact_mod_cast (show (4:ℝ) < m by linarith)
    have h₅ : m < 7 := by exact_mod_cast (show (m:ℝ) < 7 by linarith)
    unfold w₂ w₄ at hm
    rcases show m = 5 ∨ m = 6 by omega with rfl|rfl
    · apply h₂
      push_cast at hm
      linear_combination -hm/2
    · apply h₁
      push_cast at hm
      linear_combination -hm/2
  · intro m hm
    exfalso
    have h := congrArg Complex.re hm
    norm_num [w₃,w₄] at h
    have h₄ : 3 < m := by exact_mod_cast (show (3:ℝ) < m by linarith)
    have h₅ : m ≤ 4 := by exact_mod_cast (show (m:ℝ) ≤ 4 by linarith)
    have h₆ : m = 4 := by omega
    subst m
    apply h₃
    unfold w₃ w₄ at hm
    push_cast at hm
    linear_combination -hm

theorem analytic (hk : -1 < k.re) (h : LastRows.One k (fun _ => 0))
    (hn : ∀ n : ℕ, w₄ k + n ≠ 0) (i : Bool) :
    AnalyticAt ℂ (amplitude i .triple) k := by
  obtain ⟨n,hm⟩ := exists_nat_gt (-(root .triple k).re)
  have hp : 0 < (root .triple k).re + n := by linarith
  have ht := (diff_k .triple n).analyticAt k
  have hx : tailProd .triple n k (root .triple k) ≠ 0 := (LastRows.tail hk h n).self_of_nhds (by
    intro he
    exact hn 0 (by simp [show w₄ k = 0 from he])) hn
  have h' : AnalyticAt ℂ (answer i .triple n) k := (numerator_k i hk hp).div ht hx
  apply h'.congr
  have hs : ∀ᶠ w in 𝓝 k, 0 < (root .triple w).re + n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root .triple).continuous).add continuous_const)).mem_nhds hp
  filter_upwards [hs,ht.continuousAt.eventually_ne hx,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

theorem half (hs : LimitDouble.Recurs false .triple) : Regular (-1/2) (error .triple) := by
  have hp : w₄ (-1/2) = -↑(7:ℕ) := by norm_num [w₄]
  have hk : -1 < (-1/2:ℂ).re := by norm_num
  obtain ⟨R,hr,hu,hd⟩ := LastRows.around hk
    (clean hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-↑(7:ℕ))) hp
  have hD : ∀ᶠ z in 𝓝 (-1/2:ℂ), ∀ w ∈ closedBall (-↑(7:ℕ):ℂ) R, w ≠ -↑(7:ℕ) →
      tailProd .triple (7+1) z w ≠ 0 := by
    filter_upwards [hd] with z hz w hw hn using hz w hw hn hn
  obtain ⟨g,hg,he⟩ := CrossMoving.remove (f := .triple) (E := fun _ => -1) hk hp
    analyticAt_const (by norm_num) hr hu hD
  obtain ⟨H,hH,he'⟩ := VerticalTransport.triple_half hs
  refine ⟨fun z => g z - 2*((z-(-1/2))*H z),
    hg.sub (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).mul hH)),?_⟩
  filter_upwards [he,he'] with z hz hz'
  rw [error,PrincipalRatios.ratio,← hz,CrossMoving.defect,hz']
  ring

theorem regular (hq : Regular (-1/4) (error .triple)) (hq' : Regular (-3/4) (error .triple))
    (h0 : Regular 0 (error .triple)) (hs : LimitDouble.Recurs false .triple)
    (hk : -1 < k.re) (hk' : k.re ≤ 0) : Regular k (error .triple) := by
  by_cases h₁ : k = -1/4
  · exact h₁.symm ▸ hq
  by_cases h₂ : k = -3/4
  · exact h₂.symm ▸ hq'
  by_cases h₃ : k = 0
  · exact h₃.symm ▸ h0
  by_cases hn : ∀ n : ℕ, w₄ k + n ≠ 0
  · have ha := analytic hk (clean hk hk' h₁ h₂ h₃ 0) hn
    exact ⟨error .triple,(ha true).sub (analyticAt_const.mul (ha false)),EventuallyEq.rfl⟩
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  have h := congrArg Complex.re hn
  norm_num [w₄] at h
  have h₄ : 5 < n := by exact_mod_cast (show (5:ℝ) < n by linarith)
  have h₅ : n ≤ 9 := by exact_mod_cast (show (n:ℝ) ≤ 9 by linarith)
  unfold w₄ at hn
  rcases show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega with rfl|rfl|rfl|rfl
  · exfalso
    apply h₂
    push_cast at hn
    linear_combination -hn/4
  · have h₆ : k = -1/2 := by push_cast at hn;linear_combination -hn/4
    exact h₆.symm ▸ half hs
  · exfalso
    apply h₁
    push_cast at hn
    linear_combination -hn/4
  · exfalso
    apply h₃
    push_cast at hn
    linear_combination -hn/4

end Cue.LastStrip
