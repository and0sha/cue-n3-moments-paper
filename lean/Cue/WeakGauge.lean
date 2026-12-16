import Cue.LogGauge
import Cue.Equation
import Cue.Physical

/-!
# Transport of the weak equation under the log-radius involution

This calculation differentiates the test functions, never the moment.
The dual exponential absorbs the factor from the inversion and the
degree-eleven coefficient reversal simultaneously.
-/

noncomputable section
namespace Cue.WeakGauge

open Complex WeakParts Filter
open scoped ContDiff Topology

def adjointS (φ : ℝ → ℂ) (k : ℂ) (s : ℝ) :=
  ∑ j ∈ Finset.range 7, (-1:ℂ)^j * iteratedDeriv j
    (fun y : ℝ => Gauge.q k j (exp y) * φ y) s

def dual (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) :=
  (9:ℂ)^k * exp (2 * (-k) * (t:ℂ)) * exp (↑(-t : ℝ))^11 * φ (-t)

variable {φ : ℝ → ℂ} {a : ℝ}

theorem dual_smooth (k : ℂ) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dual k φ) := by
  have ha : ContDiff ℝ ∞ (fun x : ℝ => exp (↑(-x : ℝ))) :=
    Complex.contDiff_exp.comp (ofRealCLM.contDiff.comp contDiff_id.neg)
  exact ((contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul ofRealCLM.contDiff))).mul (ha.pow 11)).mul (hφ.comp contDiff_id.neg)

theorem dual_vanish (k : ℂ) (h : φ =ᶠ[𝓝 a] 0) : dual k φ =ᶠ[𝓝 (-a)] 0 := by
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 (-a)) (𝓝 a) := by
    simpa using (continuous_neg.tendsto (-a))
  filter_upwards [h.comp_tendsto ht] with x hx
  simp only [dual, show φ (-x) = 0 from hx, mul_zero, Pi.zero_apply]

private def base (k : ℂ) (φ : ℝ → ℂ) (i : ℕ) (s : ℝ) :=
  exp (s:ℂ)^11 * Gauge.p k i (exp (↑(-s : ℝ))) * φ s

private theorem base_smooth (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (i : ℕ) :
    ContDiff ℝ ∞ (base k φ i) :=
  (((Complex.contDiff_exp.comp ofRealCLM.contDiff).pow 11).mul
    ((p_smooth k i).comp contDiff_id.neg)).mul hφ

private theorem sign_binomial (k : ℂ) (i j : ℕ) :
    (-1 : ℂ)^i * Euler.binom (-k) i j = (-1 : ℂ)^j * Euler.binom k i j := by
  by_cases h : i < j
  · simp [Euler.binom, Nat.choose_eq_zero_of_lt h]
  have hz : (-1:ℂ)^i * (-1:ℂ)^(i-j) = (-1:ℂ)^j := by
    rw [show (-1:ℂ)^i = (-1:ℂ)^j * (-1:ℂ)^(i-j) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      mul_assoc, ← mul_pow]
    simp
  rw [Euler.binom, Euler.binom, mul_neg, neg_pow (2*k)]
  linear_combination (↑(i.choose j) * (-1:ℂ)^j * (2*k)^(i-j)) * hz

private theorem dual_one (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) {i : ℕ} (hi : i < 7) :
    (-1 : ℂ)^i * iteratedDeriv i (fun x : ℝ => Gauge.p k i (exp x) * dual k φ x) t =
    (9:ℂ)^k * exp (2 * (-k) * (t:ℂ)) *
      ∑ j ∈ Finset.range 7, (-1:ℂ)^j * Euler.binom k i j * iteratedDeriv j (base k φ i) (-t) := by
  have hs : ContDiff ℝ 6 (fun x : ℝ => Gauge.p k i (exp x) * dual k φ x) :=
    ((p_smooth k i).mul (dual_smooth k hφ)).of_le (by decide)
  have h (y : ℝ) : Gauge.p k i (exp y) * dual k φ y =
      (9 : ℂ)^(- -k) * (Real.exp y : ℂ)^(2 * -k) * base k φ i (-y) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
    unfold dual base
    rw [neg_neg, neg_neg, mul_comm (y:ℂ) (2 * -k)]
    ring
  rw [LogGauge.binomial (-k) hs.contDiffAt h hi, neg_neg]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sign_binomial]
  ring

private theorem expand (k : ℂ) (φ : ℝ → ℂ) {j : ℕ} (hj : j < 7) (s : ℝ) :
    Gauge.q k j (exp s) * φ s =
      ∑ i ∈ Finset.range 7, Euler.binom k i j * base k φ i s := by
  rw [Gauge.coefficients k (Complex.exp_ne_zero _) ⟨j,hj⟩, Euler.reversed, Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.Ico j 7, Euler.binom k i j * base k φ i s := by
      apply Finset.sum_congr rfl
      intro i _
      unfold base
      rw [ofReal_neg, exp_neg]
      ring
    _ = _ := by
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i hi hn
        have hij : i < j := Nat.lt_of_not_ge
          (fun h => hn (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hi⟩))
        simp [Euler.binom, Nat.choose_eq_zero_of_lt hij]

private theorem expand_deriv (k : ℂ) (hφ : ContDiff ℝ ∞ φ) {j : ℕ} (hj : j < 7) (s : ℝ) :
    iteratedDeriv j (fun y : ℝ => Gauge.q k j (exp y) * φ y) s =
      ∑ i ∈ Finset.range 7, Euler.binom k i j * iteratedDeriv j (base k φ i) s := by
  have hs (i : ℕ) : ContDiff ℝ j (fun y => Euler.binom k i j * base k φ i y) :=
    (contDiff_const.mul (base_smooth k hφ i)).of_le (by
      rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  rw [funext (expand k φ hj), iteratedDeriv_fun_sum
    (f := fun i y => Euler.binom k i j * base k φ i y) (fun i _ => (hs i).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

/-- Intertwining identity for the two formal transposes. -/
theorem dual_factor (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    adjoint (dual k φ) k t =
      (9 : ℂ)^k * exp (2 * (-k) * (t:ℂ)) * adjointS φ k (-t) := by
  let c := (9 : ℂ)^k * exp (2 * (-k) * (t:ℂ))
  calc
    _ = c * ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7,
          (-1:ℂ)^j * Euler.binom k i j * iteratedDeriv j (base k φ i) (-t) := by
      rw [adjoint, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ h => dual_one k hφ t (Finset.mem_range.mp h)
    _ = _ := by
      rw [Finset.sum_comm, adjointS]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [expand_deriv k hφ (Finset.mem_range.mp hj), Finset.mul_sum]
      simp only [mul_assoc]

theorem integrand (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    Haar.moment t k * adjoint (dual k φ) k t =
      Physical.original k (Real.exp (-t)) * adjointS φ k (-t) := by
  rw [dual_factor k hφ, Physical.moment_eq,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, cpow_neg, mul_neg, neg_mul,
    exp_neg, mul_comm (t:ℂ) (2*k)]
  have h : (9 : ℂ)^k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  field_simp [exp_ne_zero]

/-- The distributional equation in s on the whole axis in log s. The
test may cross s = 1/9, s = 1 or both, with no interior boundary terms. -/
theorem weak_s {l r : ℝ} {k : ℂ} (hlr : l ≤ r) (hφ : ContDiff ℝ ∞ φ)
    (hl : φ =ᶠ[𝓝 l] 0) (hr : φ =ᶠ[𝓝 r] 0) (hk : 0 < k.re) :
    (∫ s in l..r, Physical.original k (Real.exp s) * adjointS φ k s) = 0 := by
  have hu := Equation.weak_positive (neg_le_neg hlr) (dual_smooth k hφ)
    (dual_vanish k hr) (dual_vanish k hl) hk
  simp_rw [integrand k hφ] at hu
  rw [intervalIntegral.integral_comp_neg (fun s => Physical.original k (Real.exp s) *
    adjointS φ k s), neg_neg, neg_neg] at hu
  exact hu

end Cue.WeakGauge
