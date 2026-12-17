import Cue.OriginPrimitive

/-! # Flat uniqueness for the regular singular system

Use the sup bounds supplied by flatness. Integrating a derivative
estimate at a sufficiently high order contracts the bound on all
six components, with no initial-value theorem at the singularity. -/
noncomputable section
namespace Cue.OriginFlat
open Complex Filter Set OriginNormal OriginPrimitive OriginRadial
open scoped Topology

def System (u : ℕ → ℝ → ℂ) (k : ℂ) (R : ℝ) :=
  (∀ j, ∀ x ∈ Ioc 0 R, D (u j) x = u (j+1) x) ∧
  (∀ x ∈ Ioc 0 R, u 6 x = ∑ j ∈ Finset.range 6, B k j x * u j x)

variable {k : ℂ} {R C M x : ℝ} {u : ℕ → ℝ → ℂ} {n j : ℕ}

theorem next_bound (h : Bounds k R C) (he : System u k R) (hM : 0 ≤ M)
    (hm : Estimate u R M n) (hj : j < 6) (hx : x ∈ Ioc 0 R) :
    ‖u (j+1) x‖ ≤ 6 * C * M * x^n := by
  have ht : x ∈ Icc 0 R := ⟨hx.1.le,hx.2⟩
  have hx' := hx.1
  have hc := h.one
  by_cases hj' : j+1 < 6
  · exact (hm _ hj' x ht).trans (by
      have h1 : 1 ≤ 6*C := by linarith
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM h1) (by positivity))
  rw [show j+1 = 6 by omega,he.2 x hx]
  have hn : ‖(x:ℂ)‖ ≤ R := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact hx.2
  have hv (i : ℕ) (hi : i ∈ Finset.range 6) :
      ‖B k i x * u i x‖ ≤ C * (M * x^n) := by
    rw [norm_mul]
    exact mul_le_mul (h.le _ (Finset.mem_range.mp hi) _ hn)
      (hm _ (Finset.mem_range.mp hi) _ ht) (norm_nonneg _) (zero_le_one.trans hc)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hv).trans_eq
    (by simp [mul_assoc]))

theorem derivative (h : Bounds k R C) (he : System u k R) (hM : 0 ≤ M)
    (hm : Estimate u R M (n+1)) (hj : j < 6) (hx : x ∈ Ioc 0 R) :
    ‖deriv (u j) x‖ ≤ (12 * C * M) * x^n := by
  have hu := next_bound h he hM hm hj hx
  rw [← he.1 j x hx,D,norm_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hx.1,
    norm_ofNat,pow_succ] at hu
  apply le_of_mul_le_mul_left _ (show 0 < x/2 by linarith [hx.1])
  exact hu.trans_eq (by ring)

theorem improve (h : Bounds k R C) (he : System u k R) (hu : Smooth u R)
    (hz : Flat u) (hM : 0 ≤ M) (hm : Estimate u R M (n+1)) :
    Estimate u R ((12*C/((n:ℝ)+1))*M) (n+1) := by
  rw [div_mul_eq_mul_div]
  intro j hj t ht
  exact primitive (hu j) (by simpa using hz j 0)
    (fun _ hx => derivative h he hM hm hj hx) ht

theorem vanishes (h : Bounds k R C) (he : System u k R) (hu : Smooth u R)
    (hz : Flat u) (hx : x ∈ Icc 0 R) : u 0 x = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (12*C)
  let d := 12*C/((n:ℝ)+1)
  have hc : 0 < C := zero_lt_one.trans_le h.one
  have hd : 0 ≤ d := by unfold d;positivity
  have hd' : d < 1 := (div_lt_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)
  obtain ⟨M,hM,hm⟩ := initial hu hz (n+1)
  have hi (i : ℕ) : Estimate u R (d^i*M) (n+1) := by
    induction i with
    | zero => simpa using hm
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact improve h he hu hz (by positivity) ih
  have hl : Tendsto (fun i : ℕ => d^i*M*x^(n+1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').mul_const M
      ).mul_const (x^(n+1)))
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hl
    (fun i => hi i 0 (by decide) _ hx)) (norm_nonneg _))

end Cue.OriginFlat
