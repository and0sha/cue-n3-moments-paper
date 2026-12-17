import Cue.OriginNormal

/-! # Power bounds for functions flat at zero

The fundamental theorem of calculus supplies both the initial bound
of every order and the improvement by the reciprocal exponent. -/
noncomputable section
namespace Cue.OriginPrimitive
open Complex Filter Set MeasureTheory intervalIntegral OriginNormal
open scoped Topology ContDiff

def Estimate (u : ℕ → ℝ → ℂ) (R M : ℝ) (N : ℕ) :=
  ∀ j < 6, ∀ x ∈ Icc 0 R, ‖u j x‖ ≤ M * x^N

def Smooth (u : ℕ → ℝ → ℂ) (R : ℝ) :=
  ∀ j, ∀ x ∈ Icc 0 R, ContDiffAt ℝ ∞ (u j) x

def Flat (u : ℕ → ℝ → ℂ) :=
  ∀ j n, iteratedDeriv n (u j) 0 = 0

variable {R M : ℝ} {u : ℕ → ℝ → ℂ} {n : ℕ}

theorem primitive {f : ℝ → ℂ} (hf : ∀ x ∈ Icc 0 R, ContDiffAt ℝ ∞ f x) (h₀ : f 0 = 0)
    (hd : ∀ x ∈ Ioc 0 R, ‖deriv f x‖ ≤ M * x^n) {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖f x‖ ≤ (M / ((n:ℝ)+1)) * x^(n+1) := by
  have hs (t : ℝ) (ht : t ∈ uIcc 0 x) := hf t (by
    rw [uIcc_of_le hx.1] at ht
    exact ⟨ht.1,ht.2.trans hx.2⟩)
  have hc : ContinuousOn (deriv f) (uIcc 0 x) := fun t ht =>
    (show ContDiffAt ℝ ∞ (deriv f) t from
      (hs t ht).derivWithin (by simp)).continuousAt.continuousWithinAt
  have he := integral_deriv_eq_sub (fun t ht => (hs t ht).differentiableAt (by simp))
    hc.intervalIntegrable
  rw [h₀,sub_zero] at he
  rw [← he]
  refine (norm_integral_le_of_norm_le hx.1
    (.of_forall fun t ht => hd t ⟨ht.1,ht.2.trans hx.2⟩)
    ((intervalIntegrable_pow n).const_mul M)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
  ring

theorem initial (hu : Smooth u R) (hz : Flat u) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ Estimate u R M n := by
  induction n generalizing u with
  | zero =>
    obtain ⟨M,hM,hm⟩ := bound isCompact_Icc u
      (fun j t ht => (hu j t ht).continuousAt.continuousWithinAt) 6
    exact ⟨M,zero_lt_one.trans_le hM,by simpa [Estimate] using hm⟩
  | succ n ih =>
    let v (j : ℕ) := deriv (u j)
    have hv : Smooth v R := fun j x hx => (hu j x hx).derivWithin (by simp)
    have hz' : Flat v := fun j m => by rw [show v j = deriv (u j) from rfl,← iteratedDeriv_succ',hz]
    obtain ⟨M,hM,hm⟩ := ih hv hz'
    exact ⟨M/((n:ℝ)+1),by positivity,fun j hj _ hx =>
      primitive (hu j) (by simpa using hz j 0) (fun t ht => hm j hj t ⟨ht.1.le,ht.2⟩) hx⟩

end Cue.OriginPrimitive
