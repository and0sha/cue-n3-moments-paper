import Cue.VerticalPeriod

/-! # Vertical polynomial growth and period one force constancy
Cauchy estimates annihilate a sufficiently high derivative. The first
derivative of a periodic function cannot be a nonzero constant. -/
noncomputable section
namespace Cue.VerticalLiouville
open Set Function

variable {F : ℂ → ℂ}

theorem high (hd : Differentiable ℂ F) {C : ℝ} {N : ℕ} (hc : 0 ≤ C)
    (h : ∀ z, ‖F z‖ ≤ C*(1+‖z‖)^N) (c : ℂ) : iteratedDeriv (N+1) F c = 0 := by
  apply norm_le_zero_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  let A := ((N+1).factorial:ℝ) * (C*2^N)
  let R := max (A/ε) (1+‖c‖)
  have hr : 1+‖c‖ ≤ R := le_max_right _ _
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hs : A / R ≤ ε := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hε).mp (le_max_left _ _)
  have hb (z : ℂ) (hz : z ∈ Metric.sphere c R) : ‖F z‖ ≤ C*(2*R)^N := by
    rw [Metric.mem_sphere,dist_eq_norm] at hz
    exact (h z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_le_norm_sub_add z c]) N) hc)
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (N+1)
    hp hd.diffContOnCl hb).trans
  apply le_trans _ hs
  rw [mul_pow,pow_succ,← mul_assoc C,← mul_assoc,
    mul_comm (R^N) R,mul_div_mul_right _ _ (pow_ne_zero N hp.ne')]

theorem descent (hd : Differentiable ℂ F) (hp : Periodic F 1)
    (n : ℕ) (h : ∀ z, iteratedDeriv n F z = 0) (x y : ℂ) : F x = F y := by
  induction n generalizing F x y with
  | zero =>
    simp only [iteratedDeriv_zero] at h
    rw [h x,h y]
  | succ n ih =>
    have hd' : Differentiable ℂ (deriv F) := fun z => (hd.analyticAt z).deriv.differentiableAt
    have hp' : Periodic (deriv F) 1 := by
      intro z
      rw [← deriv_comp_add_const F 1 z,show (fun x => F (x+1)) = F from funext hp]
    simp only [iteratedDeriv_succ'] at h
    let a := deriv F 0
    have ha (z : ℂ) : deriv F z = a := ih hd' hp' h z 0
    let G (z : ℂ) := F z - a*z
    have he (z : ℂ) : HasDerivAt G 0 z := by
      have hh := (hd z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)
      rw [mul_one,ha z,sub_self] at hh
      exact hh
    have hg := is_const_of_deriv_eq_zero (fun z => (he z).differentiableAt)
      (fun z => (he z).deriv)
    have h₁ := hg (0+1) 0
    have hz : a = 0 := by
      unfold G at h₁
      rw [hp 0,zero_add,mul_one,mul_zero,sub_zero] at h₁
      exact sub_eq_self.mp h₁
    exact is_const_of_deriv_eq_zero hd (fun z => (ha z).trans hz) x y

theorem constant (F : ℂ → ℂ) (ha : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z)
    (hg : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖F z‖ ≤ C*(1+|z.im|)^N) : ∀ z : ℂ, 0 < z.re → F z = F 1 := by
  obtain ⟨hd,ht,he⟩ := VerticalPeriod.extend ha hp
  obtain ⟨C,N,hC,h⟩ := hg
  obtain ⟨D,hD,hb⟩ := VerticalPeriod.bound hd ht (N := N) hC (fun z hl hu hi => by
    rw [he z (lt_of_lt_of_le zero_lt_one hl)]
    exact h z hl hu hi)
  intro z hz
  rw [← he z hz,← he 1 (by norm_num)]
  exact descent hd ht (N+1) (high hd hD hb) z 1

end Cue.VerticalLiouville
