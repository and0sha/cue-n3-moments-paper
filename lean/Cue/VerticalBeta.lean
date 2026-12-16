import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Vertical bounds for gamma quotients by elementary beta integrals
Translate the denominator by a positive integer until both exponents
in the beta integral have nonnegative real part. Undoing the translation
costs at most one power of the imaginary part per step. -/
noncomputable section
namespace Cue.VerticalBeta
open Complex Set

def Moderate (F : ℂ → ℂ) :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
    ‖F z‖ ≤ C*(1+|z.im|)^N

theorem Moderate.mul {F G : ℂ → ℂ} (h : Moderate F) (g : Moderate G) :
    Moderate (fun z => F z * G z) := by
  obtain ⟨A,m,hA,hf⟩ := h
  obtain ⟨B,n,hB,hg⟩ := g
  refine ⟨A*B,m+n,by positivity,fun z hz hu => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf _ hz hu) (hg _ hz hu) (norm_nonneg _) (by positivity)

theorem Moderate.linear (b : ℝ) : Moderate (fun z => z+b+1) := by
  refine ⟨3+|b|,1,by positivity,fun z hz hu => ?_⟩
  rw [pow_one]
  have h := norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith : 0 < z.re)] at h
  have h' := norm_add_le z (b:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at h'
  have h'' := norm_add_le (z+b) (1:ℂ)
  rw [norm_one] at h''
  nlinarith [abs_nonneg z.im,abs_nonneg b]

theorem Moderate.base {c : ℝ} (hc : 0 < c) : Moderate (fun z => (c:ℂ)^z) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => c ^ x) (Icc 1 2) from
      (continuous_const.rpow continuous_id (fun _ => .inl hc.ne')).continuousOn)
  refine ⟨|D|,0,abs_nonneg _,fun z hz hu => ?_⟩
  rw [pow_zero,mul_one,norm_cpow_eq_rpow_re_of_pos hc]
  exact (le_trans (le_abs_self _) ((hD z.re ⟨hz,hu⟩).trans (le_abs_self _)))

theorem beta_bound {x y : ℂ} (hx : 1 ≤ x.re) (hy : 1 < y.re) :
    ‖betaIntegral x y‖ ≤ 1 := by
  have h : ∀ t ∈ uIoc (0:ℝ) 1, ‖(t:ℂ)^(x-1)*(1-(t:ℂ))^(y-1)‖ ≤ 1 := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    obtain ⟨ht,hu⟩ := ht
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos ht,← ofReal_one,← ofReal_sub,
      ofReal_one,norm_cpow_eq_rpow_re_of_nonneg (sub_nonneg.mpr hu)
        (by rw [sub_re,one_re];linarith : (y-1).re ≠ 0)]
    apply mul_le_one₀ (Real.rpow_le_one ht.le hu (by rw [sub_re,one_re];linarith))
      (Real.rpow_nonneg (sub_nonneg.mpr hu) _)
    exact Real.rpow_le_one (sub_nonneg.mpr hu) (by linarith) (by rw [sub_re,one_re];linarith)
  simpa [betaIntegral] using intervalIntegral.norm_integral_le_of_norm_le_const h

def Q (a b : ℝ) (z : ℂ) := Gamma (z+a+1) / Gamma (z+b+1)

theorem major {a b : ℝ} (ha : 0 ≤ a) (hab : a+1 < b) : Moderate (Q a b) := by
  let y := ((b-a:ℝ):ℂ)
  have hy : 1 < y.re := by rw [show y.re = b-a from ofReal_re _];linarith
  refine ⟨1/‖Gamma y‖,0,by positivity,fun z hz _ => ?_⟩
  have hx : 1 ≤ (z+a+1).re := by simp only [add_re,ofReal_re,one_re];linarith
  have h := beta_bound hx hy
  have hne := Gamma_ne_zero_of_re_pos (zero_lt_one.trans hy)
  rw [betaIntegral_eq_Gamma_mul_div _ _ (zero_lt_one.trans_le hx) (zero_lt_one.trans hy),
    show z+a+1+y = z+b+1 by simp only [y,ofReal_sub];ring,
    mul_div_right_comm,norm_mul] at h
  rw [pow_zero,mul_one,Q,le_div_iff₀ (norm_pos_iff.mpr hne)]
  exact h

theorem moderate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Moderate (Q a b) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a+1-b)
  induction n generalizing b with
  | zero => exact major ha (by push_cast at hn;linarith)
  | succ n ih =>
    have hh := (Moderate.linear b).mul (ih (b := b+1) (by linarith) (by push_cast at hn;linarith))
    obtain ⟨C,N,hC,h⟩ := hh
    refine ⟨C,N,hC,fun z hz hu => ?_⟩
    have hp : 0 < (z+b+1).re := by simp only [add_re,ofReal_re,one_re];linarith
    have he : z+b+1 ≠ 0 := by intro e;rw [e,zero_re] at hp;exact lt_irrefl _ hp
    have ht := h z hz hu
    simp only [Q] at ht
    rw [ofReal_add,ofReal_one,← add_assoc z,Gamma_add_one _ he,
      ← mul_div_assoc,mul_div_mul_left _ _ he] at ht
    exact ht

end Cue.VerticalBeta
