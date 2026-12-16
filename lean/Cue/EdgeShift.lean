import Cue.EdgeSimple

/-! # Removing the vanishing factor at any translated exponent -/
noncomputable section
namespace Cue.EdgeShift
open EdgeFactors EdgeData EdgeRec EdgeMellin Cone ResidueParameter CommonDen
open Filter
open scoped Topology

variable {k : ℂ}

def node (f : Face) (j : ℕ) (k : ℂ) := root f k - j

def reduced (f : Face) (j n : ℕ) (k w : ℂ) :=
  denom (ind k) j (w-1) * tailProd f n k (w+j)

theorem product (f : Face) (j n : ℕ) (k w : ℂ) :
    denom (ind k) (j+n+1) (w-1) = (w-node f j k) * reduced f j n k w := by
  have h : denom (ind k) (j+n+1) (w-1) =
      denom (ind k) j (w-1) * denom (ind k) (n+1) (w+j-1) := by
    rw [Nat.add_assoc]
    unfold denom
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    push_cast
    congr 1
    ring
  rw [h,EdgeFactors.product f,reduced,node]
  ring

theorem apart (f : Face) (hk : Nonresonant k) (j : ℤ) :
    root f k + (j:ℂ) ≠ 0 ∧ root f k + (j:ℂ) ≠ left f k ∧ root f k + (j:ℂ) ≠ right f k := by
  obtain ⟨h₄,h₃,h₂⟩ := avoid_taylor hk (-j)
  obtain ⟨h₄₃,h₂₃,_⟩ := avoid_translates hk (2*j)
  obtain ⟨h₄₃',h₂₃',_⟩ := avoid_translates hk (-2*j)
  have h₄₂ := (avoid_translates hk j).2.2
  have h₄₂' := (avoid_translates hk (-j)).2.2
  push_cast at *
  cases f with
  | triple =>
    simp only [root,left,right]
    refine ⟨fun h => h₄ ?_,fun h => h₄₂' ?_,fun h => h₄₃' ?_⟩ <;> linear_combination h
  | radial =>
    simp only [root,left,right]
    refine ⟨fun h => h₃ ?_,fun h => h₄₃ ?_,fun h => h₂₃ ?_⟩
    · linear_combination h
    · linear_combination -h
    · linear_combination -h
  | pair =>
    simp only [root,left,right]
    refine ⟨fun h => h₂ ?_,fun h => h₂₃' ?_,fun h => h₄₂ ?_⟩
    · linear_combination h
    · linear_combination h
    · linear_combination -h


theorem head_ne (f : Face) (j : ℕ) (hk : k ∈ domain) :
    denom (ind k) j (node f j k-1) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  let l := (t:ℤ)-j
  have hn : l < 0 := sub_neg.mpr (by exact_mod_cast Finset.mem_range.mp ht)
  have hv : node f j k - 1 + t + 1 = root f k + (l:ℂ) := by
    unfold node l
    push_cast
    ring
  rw [hv,factor f]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) ?_
  · rw [ne_eq,add_eq_left]
    exact_mod_cast hn.ne
  obtain ⟨h,h₁,h₂⟩ := apart f hk.2 l
  have h' := (apart f hk.2 (l+1)).1
  have h'' := (apart f hk.2 (l+2)).1
  push_cast at h' h''
  rw [← add_assoc] at h' h''
  unfold rest
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (c_ne hk)) h) h') h'') (sub_ne_zero.mpr h₁)) (sub_ne_zero.mpr h₂)

theorem regular (f : Face) (j n : ℕ) (hk : k ∈ domain) :
    reduced f j n k (node f j k) ≠ 0 := by
  unfold reduced
  refine mul_ne_zero (head_ne f j hk) ?_
  rw [node,sub_add_cancel]
  exact nonzero f n hk

theorem diff_node (f : Face) (j : ℕ) : Differentiable ℂ (node f j) :=
  (diff_root f).sub_const _

theorem diff_w (f : Face) (j n : ℕ) (k : ℂ) :
    Differentiable ℂ (reduced f j n k) :=
  ((CommonDen.entire _ (EdgeRec.entire k) j).comp (differentiable_id.sub_const (1:ℂ))).mul
    ((EdgeFactors.diff_w f n k).comp (differentiable_id.add_const (j:ℂ)))

theorem diff_k (f : Face) (j n : ℕ) :
    Differentiable ℂ (fun z => reduced f j n z (node f j z)) := by
  have h₁ := diff_node f j
  have h₂ (i : ℕ) : Differentiable ℂ (fun z => ind z (node f j z - 1 + i + 1)) := by
    unfold ind c;fun_prop
  have h₃ (l : ℕ) : Differentiable ℂ (fun z => denom (ind z) l (node f j z - 1)) := by
    unfold denom
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (h₂ l)
  simp only [reduced,node,sub_add_cancel]
  exact (h₃ j).mul (EdgeFactors.diff_k f n)

end Cue.EdgeShift
