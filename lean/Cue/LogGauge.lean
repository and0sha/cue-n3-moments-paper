import Cue.Gauge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Conjugating the real log-radius equations

The derivatives below are real derivatives of complex-valued functions.
We require only six derivatives in a neighborhood of one point on the
normalized side. In particular a complex analytic continuation of the
physical branch in the radial variable is unnecessary.
-/

noncomputable section
namespace Cue.LogGauge

open Complex

variable {f g : ℝ → ℂ} {t : ℝ}

private theorem exp_pow (k : ℂ) (t : ℝ) :
    (Real.exp t : ℂ)^(2*k) = exp (2*k*(t : ℂ)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]

private theorem exp_derivatives (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => exp (c * (t : ℂ))) =
      fun t : ℝ => c^n * exp (c * (t : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using (ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    rw [((hd.const_mul c).cexp.const_mul (c^n)).deriv, pow_succ]
    ring

private theorem exponential (c : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => exp (c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff)

private theorem unnormalize (k : ℂ)
    (hg : ∀ y, f y = (9 : ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * g (-y)) :
    g = fun s : ℝ => (9 : ℂ)^k * exp (2*k*(s : ℂ)) * f (-s) := by
  funext s
  rw [hg, exp_pow, ofReal_neg, mul_neg, Complex.exp_neg, cpow_neg, neg_neg]
  have h : (9 : ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  field_simp [exp_ne_zero]

theorem physical_contDiffAt (k : ℂ) (hf : ContDiffAt ℝ 6 f t)
    (hg : ∀ y, f y = (9 : ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * g (-y)) :
    ContDiffAt ℝ 6 g (-t) := by
  have hh : ContDiffAt ℝ 6 f (- -t) := by simpa
  rw [unnormalize k hg]
  exact (contDiffAt_const.mul (exponential _).contDiffAt).mul
    (hh.comp (-t) contDiffAt_id.neg)

theorem binomial (k : ℂ) (hf : ContDiffAt ℝ 6 f t)
    (hg : ∀ y, f y = (9 : ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * g (-y))
    {i : ℕ} (hi : i < 7) :
    iteratedDeriv i f t =
      (9 : ℂ)^(-k) * exp (2*k*(t : ℂ)) *
        ∑ j ∈ Finset.range 7, Euler.binom k i j * iteratedDeriv j g (-t) := by
  have h' : ContDiffAt ℝ i g (-t) := (physical_contDiffAt k hf hg).of_le
    (by exact_mod_cast (show i ≤ 6 by omega))
  have hh : ContDiffAt ℝ i (fun s => g (-s)) t := h'.comp t contDiffAt_id.neg
  have he : f = fun y : ℝ => (9 : ℂ)^(-k) * (g (-y) * exp (2*k*(y : ℂ))) := by
    funext y
    rw [hg, exp_pow]
    ring
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hh (exponential _).contDiffAt]
  have hz : (∑ j ∈ Finset.range 7, Euler.binom k i j * iteratedDeriv j g (-t)) =
      ∑ j ∈ Finset.range (i+1), Euler.binom k i j * iteratedDeriv j g (-t) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hi)
    intro j _ hj
    have hij : i < j := by rw [Finset.mem_range] at hj; omega
    simp [Euler.binom, Nat.choose_eq_zero_of_lt hij]
  rw [hz, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_comp_neg, exp_derivatives, Complex.real_smul, ofReal_pow, ofReal_neg,
    ofReal_one, Euler.binom]
  ring

/-- The relation between the two real differential operators, including
the degree-eleven coefficient reversal. -/
theorem factor (k : ℂ) (hf : ContDiffAt ℝ 6 f t)
    (hg : ∀ y, f y = (9 : ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * g (-y)) :
    exp (↑(-t : ℝ)) ^ 11 *
      (∑ i ∈ Finset.range 7, Gauge.p k i (exp t) * iteratedDeriv i f t) =
    (9 : ℂ)^(-k) * exp (2*k*(t : ℂ)) *
      (∑ j ∈ Finset.range 7, Gauge.q k j (exp (↑(-t : ℝ))) * iteratedDeriv j g (-t)) := by
  let s : ℂ := exp (↑(-t : ℝ))
  have hs : s ≠ 0 := exp_ne_zero _
  have hi : s⁻¹ = exp t := by unfold s; rw [ofReal_neg, exp_neg, inv_inv]
  let a : ℂ := (9 : ℂ)^(-k) * exp (2*k*(t : ℂ))
  calc
    _ = a * ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7,
        (s^11 * Gauge.p k i s⁻¹) * Euler.binom k i j * iteratedDeriv j g (-t) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i h
      rw [binomial k hf hg (Finset.mem_range.mp h), hi]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold a s
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Gauge.coefficients k hs ⟨j, Finset.mem_range.mp hj⟩, Euler.reversed, Finset.sum_mul]
      symm
      apply Finset.sum_subset
      · intro i h
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
      · intro i h hn
        have hij : i < j := Nat.lt_of_not_ge
          (fun h' => hn (Finset.mem_Ico.mpr ⟨h', Finset.mem_range.mp h⟩))
        simp [Euler.binom, Nat.choose_eq_zero_of_lt hij]

theorem eq32 (k : ℂ) (hf : ContDiffAt ℝ 6 f t)
    (hg : ∀ y, f y = (9 : ℂ)^(-k) * (Real.exp y : ℂ)^(2*k) * g (-y)) :
    (∑ i ∈ Finset.range 7, Gauge.p k i (exp t) * iteratedDeriv i f t) = 0 ↔
    (∑ j ∈ Finset.range 7, Gauge.q k j (exp (↑(-t : ℝ))) * iteratedDeriv j g (-t)) = 0 := by
  have h₁ := pow_ne_zero 11 (exp_ne_zero (↑(-t : ℝ)))
  have h₂ : (9 : ℂ)^(-k) * exp (2*k*(t : ℂ)) ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))) (exp_ne_zero _)
  exact (mul_eq_zero_iff_left h₁).symm.trans
    ((congrArg (· = 0) (factor k hf hg)).to_iff.trans (mul_eq_zero_iff_left h₂))

end Cue.LogGauge
