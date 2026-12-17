import Cue.ExteriorClearing

/-! # Multiplicity of a root of the normalized Mellin denominator

Each of the six progressions contributes at most one zero. The three
moving progressions cannot all pass through the same point, since
w₄ - 2 w₃ + w₂ = -3/2. A zero of the denominator gives an upper bound.
The numerator can cancel part or all of this multiplicity. -/
noncomputable section
namespace Cue.ExteriorSpectrum
open Complex Filter Set ExteriorMonic
open Cone (w₄ w₃ w₂)
open scoped Topology

open Classical in
def count (n : ℕ) (p q : ℂ) := ∑ j ∈ Finset.range n, if p+j = q then 1 else (0:ℕ)

open Classical in
def removed (n : ℕ) (p q w : ℂ) :=
  ∏ j ∈ Finset.range n, if p+j = q then 1 else w+j-q

def mult (n : ℕ) (k p : ℂ) :=
  count n p 0 + count n p (-1) + count n p (-2) +
    count n p (w₃ k) + count n p (w₄ k) + count n p (w₂ k)

def unit (n : ℕ) (k p w : ℂ) :=
  removed n p 0 w * removed n p (-1) w * removed n p (-2) w *
    removed n p (w₃ k) w * removed n p (w₄ k) w * removed n p (w₂ k) w

theorem split (n : ℕ) (p q w : ℂ) :
    (∏ j ∈ Finset.range n, (w+j-q)) = (w-p)^count n p q * removed n p q w := by
  classical
  unfold count removed
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  split
  · rename_i h
    rw [← h,pow_one,mul_one]
    ring
  rw [pow_zero,one_mul]

theorem nonzero (n : ℕ) (p q : ℂ) : removed n p q p ≠ 0 := by
  unfold removed
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  · rename_i h
    exact sub_ne_zero.mpr h

theorem diff (n : ℕ) (p q : ℂ) : Differentiable ℂ (removed n p q) := by
  classical
  unfold removed
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    apply ih.mul
    split <;> fun_prop

theorem factor (n : ℕ) (k p w : ℂ) :
    D n k w = (w-p)^mult n k p * unit n k p w := by
  simp only [D,poly,Finset.prod_mul_distrib,mult,unit,pow_add]
  have h₀ := split n p 0 w
  have h₁ := split n p (-1) w
  have h₂ := split n p (-2) w
  simp only [sub_zero,sub_neg_eq_add] at h₀ h₁ h₂
  rw [h₀,h₁,h₂,split n p (w₃ k),split n p (w₄ k),split n p (w₂ k)]
  ring

theorem analytic (n : ℕ) (k p : ℂ) : AnalyticAt ℂ (unit n k p) p := by
  unfold unit
  repeat' apply AnalyticAt.mul
  all_goals exact (diff _ _ _).analyticAt _

theorem nz (n : ℕ) (k p : ℂ) : unit n k p p ≠ 0 := by
  unfold unit
  repeat' apply mul_ne_zero
  all_goals exact nonzero _ _ _

theorem hit (n : ℕ) (p q : ℂ) :
    count n p q = 0 ∨ (count n p q = 1 ∧ ∃ j : ℕ, p+j = q) := by
  classical
  by_cases h : ∃ j ∈ Finset.range n, p+j = q
  · obtain ⟨j,hj,he⟩ := h
    refine .inr ⟨?_,j,he⟩
    rw [count,Finset.sum_eq_single_of_mem j hj,if_pos he]
    intro l _ hne
    refine if_neg fun hl => hne ?_
    exact_mod_cast add_left_cancel (hl.trans he.symm)
  left
  unfold count
  exact Finset.sum_eq_zero fun j hj => if_neg (fun e => h ⟨j,hj,e⟩)

theorem progression_bound (n : ℕ) (k p : ℂ) :
    count n p (w₃ k) + count n p (w₄ k) + count n p (w₂ k) ≤ 2 := by
  have h₃ := hit n p (w₃ k)
  have h₄ := hit n p (w₄ k)
  have h₅ := hit n p (w₂ k)
  have he : ¬ (count n p (w₃ k) = 1 ∧ count n p (w₄ k) = 1 ∧ count n p (w₂ k) = 1) := by
    rintro ⟨ha,hb,hc⟩
    obtain ⟨a,ea⟩ := (h₃.resolve_left (by omega)).2
    obtain ⟨b,eb⟩ := (h₄.resolve_left (by omega)).2
    obtain ⟨c,ec⟩ := (h₅.resolve_left (by omega)).2
    unfold w₃ at ea
    unfold w₄ at eb
    unfold w₂ at ec
    have hx : 2*(b:ℂ)+2*c+3 = 4*a := by linear_combination 2*eb + 2*ec - 4*ea
    have hy : 2*b+2*c+3 = 4*a := by exact_mod_cast hx
    omega
  omega

theorem bound (n : ℕ) (k p : ℂ) : mult n k p ≤ 5 := by
  have h₀ := hit n p 0
  have h₁ := hit n p (-1)
  have h₂ := hit n p (-2)
  have h := progression_bound n k p
  unfold mult
  omega

end Cue.ExteriorSpectrum
