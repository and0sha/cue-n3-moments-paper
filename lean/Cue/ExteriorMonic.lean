import Cue.AbsoluteInterval

/-! # Monic indicial products

Dividing the indicial polynomial by its leading scalar on the punctured
parameter neighborhood leaves a monic polynomial defined at every center. -/
noncomputable section
namespace Cue.ExteriorMonic
open Complex Filter Set EdgeFactors EdgeData Cone
open ExteriorMellin (edge)
open scoped Topology

def scalar (k : ℂ) := 2 * c k
def poly (k w : ℂ) := w*(w+1)*(w+2)*(w-w₃ k)*(w-w₄ k)*(w-w₂ k)
def D (n : ℕ) (k w : ℂ) := ∏ j ∈ Finset.range n, poly k (w+j)
def other (f : Face) (k w : ℂ) := w*(w+1)*(w+2)*(w-left f k)*(w-right f k)
def tail (f : Face) (n : ℕ) (k w : ℂ) := other f k w * D n k (w+1)

variable {k w : ℂ} {n : ℕ}

theorem diff : Differentiable ℂ scalar := by unfold scalar c;fun_prop

theorem nearby (k : ℂ) : ∀ᶠ z in 𝓝[≠] k, scalar z ≠ 0 :=
  (ExteriorContinuation.nearby k).mono fun _ hz =>
    mul_ne_zero (by norm_num) (c_ne_of_nonresonant hz)

theorem monic (k w : ℂ) : ind k w = scalar k * poly k w := by
  unfold scalar poly w₂ w₃ w₄ ind
  ring

theorem scale (n : ℕ) (k w : ℂ) :
    CommonDen.denom (ind k) n (w-1) = scalar k ^ n * D n k w := by
  unfold CommonDen.denom D
  simp only [monic,show ∀ j : ℕ, w-1+j+1 = w+j by intro j;ring,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

theorem scale_tail (f : Face) (n : ℕ) (k w : ℂ) :
    tailProd f n k w = scalar k ^ (n+1) * tail f n k w := by
  have he := scale n k (w+1)
  rw [add_sub_cancel_right] at he
  rw [tailProd,he,tail,pow_succ]
  unfold rest other scalar
  ring

theorem factor (f : Face) (k w : ℂ) : poly k w = (w-root f k) * other f k w := by
  cases f <;> simp only [poly,root,left,right,other] <;> ring

theorem product (f : Face) (n : ℕ) (k w : ℂ) :
    D (n+1) k w = (w-root f k)*tail f n k w := by
  rw [D,Finset.prod_range_succ',Nat.cast_zero,add_zero,factor f,tail,D]
  simp only [Nat.cast_succ,show ∀ j : ℕ, w+((j:ℂ)+1) = w+1+j by intro j;ring]
  ring

theorem family (n : ℕ) {K V : ℂ → ℂ} (h : Differentiable ℂ K) (v : Differentiable ℂ V) :
    Differentiable ℂ (fun z => D n (K z) (V z)) := by
  have ha (i : ℕ) : Differentiable ℂ (fun z => poly (K z) (V z + i)) := by
    unfold poly w₂ w₃ w₄;fun_prop
  unfold D
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (ha n)

theorem entire (n : ℕ) (k : ℂ) : Differentiable ℂ (D n k) :=
  family n (differentiable_const k) differentiable_id

theorem moving (f : Face) (n : ℕ) :
    Differentiable ℂ (fun z => tail f n z (root f z)) := by
  have hr := diff_root f
  have h : Differentiable ℂ (fun z => other f z (root f z)) := by
    cases f <;> simp only [other,root,left,right] <;> unfold w₂ w₃ w₄ <;> fun_prop
  exact h.mul (family n differentiable_id (hr.add_const 1))

theorem fixed (f : Face) (n : ℕ) (k : ℂ) : Differentiable ℂ (tail f n k) :=
  (show Differentiable ℂ (other f k) by unfold other;fun_prop).mul
    (family n (differentiable_const k) (differentiable_id.add_const 1))

theorem far (h : edge k < w.re) : poly k w ≠ 0 := by
  rw [edge,max_lt_iff,max_lt_iff,max_lt_iff] at h
  simp only [poly,ne_eq,mul_eq_zero,sub_eq_zero]
  push Not
  repeat' constructor
  all_goals intro e;have h' := congrArg re e; norm_num at h';linarith

theorem high_ne (n : ℕ) (h : edge k < w.re) : D n k w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply far
  rw [add_re,natCast_re]
  exact h.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem punctured (n : ℕ) (k w : ℂ) : ∀ᶠ z in 𝓝[≠] w, D n k z ≠ 0 := by
  refine (((entire n k).analyticAt w).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro he
  have h := (entire n k).analyticAt
  have ha : AnalyticOnNhd ℂ (D n k) univ := fun z _ => h z
  let a : ℂ := ↑(edge k+1)
  exact high_ne n (show edge k < a.re from lt_add_one _)
    (ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ w) he (mem_univ a))

end Cue.ExteriorMonic
