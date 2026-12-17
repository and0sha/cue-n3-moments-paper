import Cue.EdgeMellin

/-! At each of the three nonintegral exponents exactly one factor
of every nonempty indicial product vanishes. -/
noncomputable section
namespace Cue.EdgeFactors
open Cone EdgeData ResidueParameter

inductive Face
  | triple
  | radial
  | pair

def root : Face → ℂ → ℂ
  | .triple => w₄
  | .radial => w₃
  | .pair => w₂

def left : Face → ℂ → ℂ
  | .triple => w₂
  | .radial => w₄
  | .pair => w₃

def right : Face → ℂ → ℂ
  | .triple => w₃
  | .radial => w₂
  | .pair => w₄

def rest (f : Face) (k w : ℂ) :=
  2*c k * w*(w+1)*(w+2)*(w-left f k)*(w-right f k)

def tailProd (f : Face) (n : ℕ) (k w : ℂ) :=
  rest f k w * CommonDen.denom (ind k) n w

variable {f : Face} {k : ℂ}

theorem factor (f : Face) (k w : ℂ) : ind k w = (w-root f k)*rest f k w := by
  cases f <;> simp only [root,left,right,rest,ind,w₂,w₃,w₄] <;> ring

theorem product (f : Face) (n : ℕ) (k w : ℂ) :
    CommonDen.denom (ind k) (n+1) (w-1) = (w-root f k) * tailProd f n k w := by
  rw [CommonDen.succ,sub_add_cancel,factor f,tailProd]
  ring

theorem diff_root (f : Face) : Differentiable ℂ (root f) := by
  cases f <;> unfold root <;> first | unfold w₂;fun_prop | unfold w₃;fun_prop | unfold w₄;fun_prop

theorem diff_w (f : Face) (n : ℕ) (k : ℂ) :
    Differentiable ℂ (tailProd f n k) :=
  (show Differentiable ℂ (rest f k) by unfold rest;fun_prop).mul
    (CommonDen.entire _ (EdgeRec.entire k) _)

theorem diff_k (f : Face) (n : ℕ) :
    Differentiable ℂ (fun z => tailProd f n z (root f z)) := by
  have hr := diff_root f
  have hl : Differentiable ℂ (left f) := by
    cases f <;> unfold left <;> first | unfold w₂;fun_prop | unfold w₃;fun_prop | unfold w₄;fun_prop
  have ht : Differentiable ℂ (right f) := by
    cases f <;> unfold right <;> first | unfold w₂;fun_prop | unfold w₃;fun_prop | unfold w₄;fun_prop
  have ha (i : ℕ) : Differentiable ℂ (fun z => ind z (root f z + i + 1)) := by
    unfold ind c;fun_prop
  have hb : Differentiable ℂ (fun z => CommonDen.denom (ind z) n (root f z)) := by
    unfold CommonDen.denom
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (ha n)
  exact (show Differentiable ℂ (fun z => rest f z (root f z)) by unfold rest c;fun_prop).mul hb

theorem avoids (f : Face) (hk : Nonresonant k) (j : ℕ) :
    root f k + j ≠ 0 ∧ root f k + j ≠ left f k ∧ root f k + j ≠ right f k := by
  obtain ⟨h₄,h₃,h₂⟩ := avoid_taylor hk (-(j:ℤ))
  obtain ⟨h₄₃,h₂₃,_⟩ := avoid_translates hk (2*(j:ℤ))
  obtain ⟨h₄₃',h₂₃',_⟩ := avoid_translates hk (-2*(j:ℤ))
  have h₄₂ := (avoid_translates hk j).2.2
  have h₄₂' := (avoid_translates hk (-(j:ℤ))).2.2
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

theorem c_ne (hk : k ∈ domain) : c k ≠ 0 := by
  intro h
  apply EdgeRec.nz hk.1 (show 0 < (1:ℂ).re by norm_num)
  simp [ind,h]

theorem c_ne_of_nonresonant (hk : Nonresonant k) : c k ≠ 0 := by
  unfold c
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
  · intro e
    apply hk.1 (-4)
    push_cast
    linear_combination 4*e
  · intro e
    apply hk.1 (-8)
    push_cast
    linear_combination 4*e
  · intro e
    apply hk.1 (-13)
    push_cast
    linear_combination e

theorem ind_zero_of_nonresonant {w : ℂ} (hk : Nonresonant k) (h : ind k w = 0) :
    w = 0 ∨ w = -1 ∨ w = -2 ∨ w = w₃ k ∨ w = w₄ k ∨ w = w₂ k := by
  unfold ind at h
  simp only [mul_eq_zero,c_ne_of_nonresonant hk,false_or] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact .inl h
  · exact .inr (.inl (by linear_combination h))
  · exact .inr (.inr (.inl (by linear_combination h)))
  · exact .inr (.inr (.inr (.inl (by unfold w₃;linear_combination h))))
  · exact .inr (.inr (.inr (.inr (.inl (by unfold w₄;linear_combination h)))))
  · exact .inr (.inr (.inr (.inr (.inr (by unfold w₂;linear_combination h/2)))))

theorem rest_ne_of_nonresonant (f : Face) (hk : Cone.Nonresonant k) (j : ℕ) :
    rest f k (root f k + j) ≠ 0 := by
  obtain ⟨h,h₁,h₂⟩ := avoids f hk j
  have h' := (avoids f hk (j+1)).1
  have h'' := (avoids f hk (j+2)).1
  push_cast at *
  rw [← add_assoc] at h' h''
  unfold rest
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (c_ne_of_nonresonant hk)) h) h') h'') (sub_ne_zero.mpr h₁)) (sub_ne_zero.mpr h₂)

theorem rest_ne (f : Face) (hk : k ∈ domain) (j : ℕ) :
    rest f k (root f k + j) ≠ 0 :=
  rest_ne_of_nonresonant f hk.2 j

theorem nonzero_of_nonresonant (f : Face) (n : ℕ) (hk : Cone.Nonresonant k) :
    tailProd f n k (root f k) ≠ 0 := by
  unfold tailProd CommonDen.denom
  apply mul_ne_zero (by simpa using rest_ne_of_nonresonant f hk 0)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [factor f,show root f k + j + 1 = root f k + ((j+1:ℕ):ℂ) by push_cast;ring]
  exact mul_ne_zero (sub_ne_zero.mpr (by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.natCast_re,Nat.cast_add,Nat.cast_one,Complex.one_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) j])) (rest_ne_of_nonresonant f hk _)

theorem nonzero (f : Face) (n : ℕ) (hk : k ∈ domain) :
    tailProd f n k (root f k) ≠ 0 :=
  nonzero_of_nonresonant f n hk.2

end Cue.EdgeFactors
