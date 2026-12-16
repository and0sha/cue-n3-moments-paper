import Cue.LimitPeriodic
import Cue.VerticalExp

/-! # Uniqueness of the radial and triple connection factors
The radial discrepancy admits the exponential weight of the cosine
factor. The triple discrepancy has polynomial growth alone. -/
noncomputable section
namespace Cue.LimitOther
open Filter Set Complex EdgeFactors EdgeResidue ResidueParameter PrincipalRatios
open PrincipalPart LimitGrowth LimitFill LimitDouble LimitPeriodic
open scoped Topology Real

variable {k : ℂ}

theorem cosine (z : ℂ) : ‖cos (π*z)‖ ≤ Real.exp (π*|z.im|) := by
  have h₁ : ‖exp (π*z*I)‖ ≤ Real.exp (π*|z.im|) := by
    rw [norm_exp,mul_I_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
      Real.exp_le_exp,← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
  have h₂ : ‖exp (-(π*z)*I)‖ ≤ Real.exp (π*|z.im|) := by
    rw [norm_exp,mul_I_re,neg_im,neg_neg,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
      Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
  rw [cos,norm_div,Complex.norm_two,div_le_iff₀ (by norm_num)]
  linarith [norm_add_le (exp (π*z*I)) (exp (-(π*z)*I))]

theorem radial_growth {G : ℂ → ℂ} (hG : PolyBound G) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖G z * fill (error .radial) z‖ ≤ C*(1+|z.im|)^N * Real.exp (π*|z.im|) := by
  obtain ⟨C,n,hC,h⟩ := hG.mul (LimitGrowth.bound true .radial)
  obtain ⟨D,m,hD,g⟩ := hG.mul (LimitGrowth.bound false .radial)
  refine ⟨C+2*D,n+m,by positivity,fun z hl hu hi => ?_⟩
  have hz : z ∈ domain := ⟨by linarith,off_axis (by intro he;norm_num [he] at hi)⟩
  rw [equal (analytic_error hz _),error,ratio,mul_sub,mul_left_comm _ (2*cos _),
    add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (h z hl hu hi).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hC
  · rw [norm_mul,norm_mul,Complex.norm_two]
    have hx : ‖G z * amplitude false .radial z‖ ≤ D * (1+|z.im|)^(n+m) :=
      (g z hl hu hi).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (by omega)) hD)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (cosine z) (by norm_num)) hx
      (norm_nonneg _) (by positivity)).trans (by ring_nf;exact le_rfl)

theorem radial (hr : ∀ i, Recurs i .radial) (hc : Clears .radial)
    (h0 : fill (error .radial) 0 = 0) (hk : k ∈ domain) :
    amplitude true .radial k = 2 * cos (π*k) * amplitude false .radial k := by
  obtain ⟨G,ha,hG,hp⟩ := normalize hr hc
  let F := fun z => G z * fill (error .radial) z
  have h : AnalyticOnNhd ℂ F pos := fun z hz => by
    have hl : -1 < z.re := lt_trans (by norm_num) hz
    exact (ha _ hl).1.mul (analytic (hc _ hl))
  exact vanish hc h0 ha (VerticalExp.constant F h hp (radial_growth hG)) hk

theorem triple_growth : PolyBound (fill (error .triple)) := by
  obtain ⟨C,N,hC,hh⟩ :=
    (LimitGrowth.bound true .triple).sub (LimitGrowth.bound false .triple)
  refine ⟨C,N,hC,fun z hl hu hi => ?_⟩
  have hz : z ∈ domain := ⟨by linarith,off_axis (by intro he;norm_num [he] at hi)⟩
  rw [equal (analytic_error hz _),error,ratio,one_mul]
  exact hh z hl hu hi

theorem triple (hr : ∀ i, Recurs i .triple) (hc : Clears .triple)
    (h0 : fill (error .triple) 0 = 0) (hk : k ∈ domain) :
    amplitude true .triple k = amplitude false .triple k := by
  obtain ⟨G,ha,hG,hp⟩ := normalize hr hc
  let F := fun z => G z * fill (error .triple) z
  have h : AnalyticOnNhd ℂ F pos := fun z hz => by
    have hl : -1 < z.re := lt_trans (by norm_num) hz
    exact (ha _ hl).1.mul (analytic (hc _ hl))
  simpa only [ratio,one_mul] using
    vanish hc h0 ha (VerticalLiouville.constant F h hp (hG.mul triple_growth)) hk

end Cue.LimitOther
