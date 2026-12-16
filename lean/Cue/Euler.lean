import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inversion and the Euler operator, (3.1)–(3.2)

We use the principal complex power at a point of the slit plane. This
includes every positive real u. The first derivative needs only complex
differentiability of the input at 1/u. For iterates we assume the input
has an analytic germ there. These are the classical equations, not
differentiation of distributions at a critical radius.
-/

open Filter Function
open scoped Topology

noncomputable section
namespace Cue.Euler

/-- θ f evaluated using the complex derivative. -/
def theta (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

/-- The operator 2k − θ. -/
def shifted (k : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := 2 * k * f z - theta f z

/-- The exact gauge and change of variables in §3.1. -/
def gauge (k : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (9 : ℂ)^(-k) * u^(2*k) * f u⁻¹

variable {u : ℂ} {f g : ℂ → ℂ}

/-- Equation (3.1) for a differentiable input, with s = 1/u. -/
theorem theta_gauge (k : ℂ) (hu : u ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℂ f u⁻¹) :
    theta (gauge k f) u = gauge k (shifted k f) u := by
  have h₀ := Complex.slitPlane_ne_zero hu
  have hp := (hasDerivAt_id' u).cpow_const (c := 2*k) hu
  have hc := hf.hasDerivAt.comp u (hasDerivAt_inv h₀)
  have hd := (hp.const_mul ((9 : ℂ)^(-k))).mul hc
  unfold theta
  rw [show deriv (gauge k f) u = _ from hd.deriv]
  simp only [gauge, shifted, theta, Function.comp_apply, Complex.cpow_sub _ _ h₀,
    Complex.cpow_one]
  field_simp
  ring

/-- Formula (3.1) with the multiplier expressed in the s variable. -/
theorem eq31 (k : ℂ) (hu : u ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℂ f u⁻¹) :
    theta (gauge k f) u = (9 : ℂ)^(-k) * (u⁻¹)^(-(2*k)) *
      (2*k * f u⁻¹ - theta f u⁻¹) := by
  rw [theta_gauge k hu hf, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hu),
    Complex.cpow_neg u, inv_inv]
  rfl

private theorem iterate_congr (h : f =ᶠ[𝓝 u] g) (n : ℕ) :
    theta^[n] f =ᶠ[𝓝 u] theta^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    filter_upwards [eventually_eventually_nhds.mpr ih] with z hz
    exact congrArg (z * ·) (EventuallyEq.deriv_eq hz)

/-- Conjugation through arbitrary powers of the Euler operator.
The result uses equality of analytic germs before differentiating further. -/
theorem iterate_gauge (k : ℂ) (hu : u ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f u⁻¹) (n : ℕ) :
    theta^[n] (gauge k f) u = gauge k ((shifted k)^[n] f) u := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hg : AnalyticAt ℂ (shifted k f) u⁻¹ :=
      (analyticAt_const.mul hf).sub (analyticAt_id.mul hf.deriv)
    have hv : ∀ᶠ v in 𝓝 u, AnalyticAt ℂ f v⁻¹ :=
      (continuousAt_inv₀ (Complex.slitPlane_ne_zero hu)).tendsto.eventually
        hf.eventually_analyticAt
    have he : theta (gauge k f) =ᶠ[𝓝 u] gauge k (shifted k f) := by
      filter_upwards [hv, Complex.isOpen_slitPlane.mem_nhds hu] with v ha hs
      exact theta_gauge k hs ha.differentiableAt
    rw [iterate_succ_apply, iterate_succ_apply, (iterate_congr he n).eq_of_nhds, ih hg]

/-- Operator coefficients are on the left, so no derivative hits a coefficient. -/
def original (p : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 7, p j u * (theta^[j] f) u

/-- The s-side operator written in the shifted basis s¹¹ pⱼ(1/s) (2k−θ)ʲ. -/
def transformed (p : ℕ → ℂ → ℂ) (k : ℂ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  s^11 * ∑ j ∈ Finset.range 7, p j s⁻¹ * ((shifted k)^[j] f) s

/-- The +11 on the u-side comes from cancelling the s¹¹ normalization. -/
theorem operator_gauge (p : ℕ → ℂ → ℂ) (k : ℂ)
    (hu : u ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f u⁻¹) :
    original p (gauge k f) u = u^11 * gauge k (transformed p k f) u := by
  have h₀ := Complex.slitPlane_ne_zero hu
  unfold original
  simp_rw [iterate_gauge k hu hf]
  simp only [gauge, transformed, inv_inv, inv_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- The two annihilation equations in (3.2) are equivalent on analytic germs.
This assertion is independent of whether the Haar integral is a solution. -/
theorem operator_zero_iff (p : ℕ → ℂ → ℂ) (k : ℂ)
    (hu : u ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f u⁻¹) :
    transformed p k f u⁻¹ = 0 ↔ original p (gauge k f) u = 0 := by
  have h₀ := Complex.slitPlane_ne_zero hu
  have h₁ : (9 : ℂ)^(-k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have h₂ : u^(2*k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h₀)
  rw [operator_gauge p k hu hf]
  simp [gauge, h₀, h₁, h₂]

/-- Single-power form of the exact intertwining factor in §3.1. -/
theorem operator_factor (p : ℕ → ℂ → ℂ) (k : ℂ)
    (hu : u ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f u⁻¹) :
    original p (gauge k f) u =
      (9 : ℂ)^(-k) * u^(2*k+11) * transformed p k f u⁻¹ := by
  rw [operator_gauge p k hu hf, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu),
    Complex.cpow_ofNat]
  unfold gauge
  ring

section Binomial

open Polynomial

private theorem theta_analytic {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (theta f) z :=
  analyticAt_id.mul hf.deriv

private theorem commute_shift {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z) :
    theta (shifted k f) z = shifted k (theta f) z := by
  have hd := (hf.differentiableAt.hasDerivAt.const_mul (2*k)).sub
    (theta_analytic hf).differentiableAt.hasDerivAt
  change z * deriv (shifted k f) z = 2*k * (z * deriv f z) - z * deriv (theta f) z
  rw [show deriv (shifted k f) z = _ from hd.deriv]
  ring

private theorem commute_shift_iterate {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z) (n : ℕ) :
    theta^[n] (shifted k f) z = shifted k (theta^[n] f) z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he : theta (shifted k f) =ᶠ[𝓝 z] shifted k (theta f) :=
      hf.eventually_analyticAt.mono fun _ hx => commute_shift k hx
    rw [iterate_succ_apply, iterate_succ_apply, (iterate_congr he n).eq_of_nhds]
    exact ih (theta_analytic hf)

/-- Evaluate a polynomial in θ on a function at one point. This map
is linear in the polynomial even though θ is a differential operator. -/
private def jet (f : ℂ → ℂ) (z : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  lsum (fun j => LinearMap.id.smulRight (theta^[j] f z))

private theorem jet_monomial (f : ℂ → ℂ) (z : ℂ) (j : ℕ) (a : ℂ) :
    jet f z (monomial j a) = a * theta^[j] f z := by
  rw [jet, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

private theorem jet_shift {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z) (p : ℂ[X]) :
    jet (shifted k f) z p = jet f z ((C (2*k) - X) * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [sub_mul, C_mul_monomial, X_mul_monomial, map_sub, jet_monomial, jet_monomial,
      jet_monomial, commute_shift_iterate k hf n, iterate_succ_apply']
    unfold shifted
    ring

private theorem jet_pow {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z) (n : ℕ) :
    jet f z ((C (2*k) - X)^n) = (shifted k)^[n] f z := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, ← show monomial 0 (1 : ℂ) = 1 by simp, jet_monomial, one_mul]
    rfl
  | succ n ih =>
    have hg : AnalyticAt ℂ (shifted k f) z :=
      (analyticAt_const.mul hf).sub (theta_analytic hf)
    rw [pow_succ', ← jet_shift k hf, ih hg, iterate_succ_apply]

/-- The coefficient of θʲ in (2k − θ)ⁱ. -/
def binom (k : ℂ) (i j : ℕ) : ℂ :=
  (i.choose j : ℂ) * (-1)^j * (2*k)^(i-j)

/-- The binomial expansion as an identity of derivatives of analytic germs. -/
theorem shifted_binomial {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z) (i : ℕ) :
    (shifted k)^[i] f z =
      ∑ j ∈ Finset.range (i+1), binom k i j * theta^[j] f z := by
  rw [← jet_pow k hf, sub_eq_add_neg, add_comm (C (2*k)), add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← jet_monomial]
  congr 1
  rw [← C_mul_X_pow_eq_monomial]
  rw [neg_pow]
  simp only [binom, map_mul, map_pow, C_eq_natCast, map_neg, map_one]
  ring

private theorem shifted_binomial_seven {z : ℂ} (k : ℂ) (hf : AnalyticAt ℂ f z)
    {i : ℕ} (hi : i < 7) :
    (shifted k)^[i] f z =
      ∑ j ∈ Finset.range 7, binom k i j * theta^[j] f z := by
  rw [shifted_binomial k hf]
  apply Finset.sum_subset (Finset.range_mono hi)
  intro j _ hj
  have hij : i < j := Nat.lt_of_not_ge (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  simp [binom, Nat.choose_eq_zero_of_lt hij]

/-- The normalized coefficient Qⱼ. Terms with i < j vanish. -/
def reversed (p : ℕ → ℂ → ℂ) (k : ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.Ico j 7, (s^11 * p i s⁻¹) * binom k i j

/-- The shift-basis and Euler-basis forms of the s-side operator coincide. -/
theorem transformed_expansion {s : ℂ} (p : ℕ → ℂ → ℂ) (k : ℂ) (hf : AnalyticAt ℂ f s) :
    transformed p k f s = original (reversed p k) f s := by
  calc
    _ = ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7,
        (s^11 * p i s⁻¹) * binom k i j * theta^[j] f s := by
      rw [transformed, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [shifted_binomial_seven k hf (Finset.mem_range.mp hi), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm, original]
      apply Finset.sum_congr rfl
      intro j _
      rw [reversed, Finset.sum_mul]
      symm
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i hi hn
        have hij : i < j := Nat.lt_of_not_ge
          (fun h => hn (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hi⟩))
        simp [binom, Nat.choose_eq_zero_of_lt hij]

/-- Equivalence (3.2) in the Euler bases, assuming the stated coefficient
relation at s = 1/u. No derivatives of any coefficient functions are used. -/
theorem eq32_iff (p q : ℕ → ℂ → ℂ) (k : ℂ)
    (hu : u ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f u⁻¹)
    (hq : ∀ j : Fin 7, q j.val u⁻¹ =
      ∑ i ∈ Finset.Ico j.val 7, ((u⁻¹)^11 * p i u) *
        (i.choose j.val : ℂ) * (-1)^j.val * (2*k)^(i-j.val)) :
    original q f u⁻¹ = 0 ↔ original p (gauge k f) u = 0 := by
  rw [← operator_zero_iff p k hu hf, transformed_expansion p k hf]
  suffices original q f u⁻¹ = original (reversed p k) f u⁻¹ by rw [this]
  unfold original
  apply Finset.sum_congr rfl
  intro j hj
  rw [hq ⟨j, Finset.mem_range.mp hj⟩]
  simp only [reversed, inv_inv, binom, mul_assoc]

end Binomial

end Cue.Euler
