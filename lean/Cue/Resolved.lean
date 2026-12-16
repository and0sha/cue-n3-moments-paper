import Cue.Endpoint
import Cue.Laurent
import Mathlib.Algebra.BigOperators.Fin

/-!
# Separated normal-crossing integrals in dimension four

This is the endpoint step of the distributional continuation argument.
On a positive orthant after a change of variables, a separated term has
four smooth one-variable amplitudes and a scalar entire weight. We
construct the continuation, locate its possible poles and give a common
regularization by the fourth power, even for test-dependent finite sums.

The change of variables itself is not constructed here. A general smooth
amplitude in several variables need not be a finite sum of separated terms.
-/

open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Cue.Resolved

open Endpoint

/-- Argument of the endpoint Mellin transform for the weight x^(ak+b). -/
def exponent (a b : ℕ) (k : ℂ) : ℂ := (a : ℂ)*k + (b : ℂ) + 1

private theorem exponent_analytic (a b : ℕ) (z : ℂ) : AnalyticAt ℂ (exponent a b) z :=
  ((analyticAt_const.mul analyticAt_id).add analyticAt_const).add analyticAt_const

private theorem exponent_pos (a b : ℕ) {k : ℂ} (hk : 0 < k.re) :
    0 < (exponent a b k).re := by
  simp only [exponent, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.one_re]
  positivity

private theorem slope_pos {a b n : ℕ} {k : ℂ} (h : exponent a b k + n = 0) :
    0 < a := by
  by_contra! h₀
  have he := congrArg Complex.re h
  simp only [exponent, Nat.eq_zero_of_le_zero h₀, Nat.cast_zero, zero_mul, zero_add,
    Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) n]

/-- The actual candidates are -(b+1+n)/a for positive a. -/
theorem negative_rational {a b n : ℕ} {k : ℂ} (h : exponent a b k + n = 0) :
    ∃ r : ℚ, r < 0 ∧ k = (r : ℂ) := by
  have ha := slope_pos h
  refine ⟨-(((b : ℚ) + 1 + n) / a), neg_neg_of_pos (by positivity), ?_⟩
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  push_cast
  unfold exponent at h
  rw [eq_neg_iff_add_eq_zero]
  field_simp
  linear_combination h

/-- A pole of the endpoint transform is rescaled by the multiplicity a. -/
theorem factor_residue {a b n : ℕ} {k : ℂ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h : exponent a b k + n = 0) :
    HasResidue (fun z => ac f (exponent a b z)) k
      (((deriv^[n] f) 0 / (n.factorial : ℂ)) / a) := by
  obtain ⟨g, hg, hv, he⟩ := residue_nonpos hf n
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (slope_pos h).ne'
  have hk : exponent a b k = -(n : ℂ) := eq_neg_of_add_eq_zero_left h
  rw [← hk] at hg hv he
  have hm := exponent_analytic a b k
  have ht : Tendsto (exponent a b) (𝓝[≠] k) (𝓝[≠] (exponent a b k)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hm.continuousAt.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun heq => (show z ≠ k from hz)
      (mul_left_cancel₀ ha (add_right_cancel (add_right_cancel heq)))
  refine ⟨fun z => g (exponent a b z) / a,
    ((hg.comp (f := exponent a b) hm).div analyticAt_const ha), by simp only [hv], ?_⟩
  filter_upwards [ht.eventually he] with z hz
  rw [hz]
  unfold exponent
  field_simp
  ring

/-- A witness to the pole-order bound, as a statement about a punctured germ. -/
def Clears (m : ℕ) (F : ℂ → ℂ) (k : ℂ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G k ∧ ∀ᶠ z in 𝓝[≠] k, G z = (z-k)^m * F z

theorem factor_clears (a b : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℂ) :
    Clears 1 (fun z => ac f (exponent a b z)) k := by
  by_cases h : ∀ n : ℕ, exponent a b k + n ≠ 0
  · have ha := (ac_regular hf h).comp (f := exponent a b) (exponent_analytic a b k)
    exact ⟨_, ((analyticAt_id.sub analyticAt_const).pow 1).mul ha,
      Eventually.of_forall fun _ => rfl⟩
  push Not at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨g,hg,_,he⟩ := factor_residue hf hn
  exact ⟨g, hg, by simpa only [pow_one] using he⟩

private theorem analytic_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {k : ℂ}
    (h : ∀ i, AnalyticAt ℂ (F i) k) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, F i z) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem analytic_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {k : ℂ}
    (h : ∀ i, AnalyticAt ℂ (F i) k) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, F i z) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- One separated four-variable chart. The factor x_i^b_i includes
the monomial Jacobian. Variables with a_i = 0 are allowed. -/
structure Chart where
  a : Fin 4 → ℕ
  b : Fin 4 → ℕ
  f : Fin 4 → ℝ → ℂ
  smooth : ∀ i, ContDiff ℝ ∞ (f i)

namespace Chart

def original (D : Chart) (k : ℂ) := ∏ i, raw (D.f i) (exponent (D.a i) (D.b i) k)

def continued (D : Chart) (k : ℂ) := ∏ i, ac (D.f i) (exponent (D.a i) (D.b i) k)

def candidate (D : Chart) (k : ℂ) : Prop :=
  ∃ i : Fin 4, ∃ n : ℕ, exponent (D.a i) (D.b i) k + n = 0

theorem agreement (D : Chart) {k : ℂ} (hk : 0 < k.re) :
    D.continued k = D.original k :=
  Finset.prod_congr rfl fun i _ => ac_eq_raw (D.smooth i) (exponent_pos _ _ hk)

/-- Integrand of one factor before continuation. -/
def density (D : Chart) (i : Fin 4) (k : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ ((D.a i : ℂ)*k + D.b i) * D.f i x

theorem factor_integrable (D : Chart) (i : Fin 4) {k : ℂ} (hk : 0 < k.re) :
    IntervalIntegrable (D.density i k) MeasureTheory.volume 0 1 := by
  have hp := exponent_pos (D.a i) (D.b i) hk
  have h : -1 < (↑(D.a i) * k + ↑(D.b i)).re := by
    rw [exponent, Complex.add_re, Complex.one_re] at hp
    linarith
  exact (intervalIntegral.intervalIntegrable_cpow' h).mul_continuousOn
    (D.smooth i).continuous.continuousOn

theorem iterated_integral (D : Chart) {k : ℂ} (hk : 0 < k.re) :
    D.continued k =
      ∫ x₀ : ℝ in 0..1, ∫ x₁ : ℝ in 0..1, ∫ x₂ : ℝ in 0..1, ∫ x₃ : ℝ in 0..1,
        D.density 0 k x₀ * D.density 1 k x₁ * D.density 2 k x₂ * D.density 3 k x₃ := by
  rw [D.agreement hk, original, Fin.prod_univ_four]
  simp only [raw, exponent, add_sub_cancel_right, density, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

theorem meromorphic (D : Chart) : Meromorphic D.continued := by
  intro k
  unfold continued
  apply MeromorphicAt.fun_prod
  intro i
  exact (ac_meromorphic (D.smooth i) _).comp_analyticAt
    (g := exponent (D.a i) (D.b i)) (exponent_analytic _ _ _)

theorem regular (D : Chart) {k : ℂ} (h : ¬ D.candidate k) :
    AnalyticAt ℂ D.continued k := by
  unfold continued
  apply analytic_prod
  intro i
  exact (ac_regular (s := exponent (D.a i) (D.b i) k) (D.smooth i)
    (fun n hn => h ⟨i, n, hn⟩)).comp
    (f := exponent (D.a i) (D.b i)) (exponent_analytic _ _ _)

theorem pole (D : Chart) {k : ℂ} (h : ¬ AnalyticAt ℂ D.continued k) :
    ∃ r : ℚ, r < 0 ∧ k = (r : ℂ) := by
  obtain ⟨i, n, hn⟩ := not_not.mp (mt D.regular h)
  exact negative_rational hn

theorem clears (D : Chart) (k : ℂ) : Clears 4 D.continued k := by
  have h := fun i => factor_clears (D.a i) (D.b i) (D.smooth i) k
  unfold Clears at h
  choose G ha he using h
  refine ⟨fun z => ∏ i, G i z, analytic_prod _ ha, ?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  simp only [hz, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, continued]

/-- A sufficient condition for the initial strip to include Re k > -1.
This is an extra numerical condition on the chart multiplicities. -/
def admissible (D : Chart) := ∀ i, D.a i ≤ D.b i + 1

theorem strip (D : Chart) (hD : D.admissible) {k : ℂ} (hk : -1 < k.re) :
    AnalyticAt ℂ D.continued k ∧ D.continued k = D.original k := by
  have hp (i : Fin 4) : 0 < (exponent (D.a i) (D.b i) k).re := by
    by_cases hi : D.a i = 0
    · simp [hi, exponent]
      positivity
    have ha : 0 < (D.a i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    have hle : (D.a i : ℝ) ≤ (D.b i : ℝ) + 1 := by exact_mod_cast hD i
    simp only [exponent, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.one_re]
    linarith [mul_lt_mul_of_pos_left hk ha]
  refine ⟨?_, Finset.prod_congr rfl fun i _ => ac_eq_raw (D.smooth i) (hp i)⟩
  unfold continued
  apply analytic_prod
  intro i
  exact (ac_pos (D.smooth i) (hp i)).comp
    (f := exponent (D.a i) (D.b i)) (exponent_analytic _ _ _)

end Chart

/-- A test pairing presented as a finite sum of separated chart terms
with entire scalar weights. The number of terms may depend on the test. -/
structure Expansion where
  count : ℕ
  chart : Fin count → Chart
  weight : Fin count → ℂ → ℂ
  entire : ∀ i, Differentiable ℂ (weight i)

namespace Expansion

def original (D : Expansion) (k : ℂ) :=
  ∑ i, D.weight i k * (D.chart i).original k

def continued (D : Expansion) (k : ℂ) :=
  ∑ i, D.weight i k * (D.chart i).continued k

theorem agreement (D : Expansion) {k : ℂ} (hk : 0 < k.re) :
    D.continued k = D.original k := by
  simp only [continued, original, Chart.agreement _ hk]

theorem meromorphic (D : Expansion) : Meromorphic D.continued := by
  intro k
  unfold continued
  apply MeromorphicAt.fun_sum
  intro i
  exact ((D.entire i).analyticAt k).meromorphicAt.mul ((D.chart i).meromorphic k)

theorem regular (D : Expansion) {k : ℂ} (h : ∀ i, ¬ (D.chart i).candidate k) :
    AnalyticAt ℂ D.continued k := by
  unfold continued
  apply analytic_sum
  intro i
  exact ((D.entire i).analyticAt k).mul ((D.chart i).regular (h i))

theorem pole (D : Expansion) {k : ℂ} (h : ¬ AnalyticAt ℂ D.continued k) :
    ∃ r : ℚ, r < 0 ∧ k = (r : ℂ) := by
  have hn := mt D.regular h
  push Not at hn
  obtain ⟨i, j, n, he⟩ := hn
  exact negative_rational he

theorem clears (D : Expansion) (k : ℂ) : Clears 4 D.continued k := by
  have h := fun i => (D.chart i).clears k
  unfold Clears at h
  choose G ha he using h
  refine ⟨fun z => ∑ i, D.weight i z * G i z,
    analytic_sum _ (F := fun i z => D.weight i z * G i z)
      (fun i => ((D.entire i).analyticAt k).mul (ha i)), ?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  rw [continued, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hz i, mul_left_comm]

theorem strip (D : Expansion) (hD : ∀ i, (D.chart i).admissible)
    {k : ℂ} (hk : -1 < k.re) :
    AnalyticAt ℂ D.continued k ∧ D.continued k = D.original k := by
  have hh := fun i => (D.chart i).strip (hD i) hk
  unfold continued original
  refine ⟨?_, Finset.sum_congr rfl fun i _ => congrArg (D.weight i k * ·) (hh i).2⟩
  apply analytic_sum
  intro i
  exact ((D.entire i).analyticAt k).mul (hh i).1

/-- Under the chart multiplicity condition aᵢ ≤ bᵢ + 1, every
singularity occurs at a rational parameter at most -1. -/
theorem pole_le (D : Expansion) (hD : ∀ i, (D.chart i).admissible)
    {k : ℂ} (hk : ¬ AnalyticAt ℂ D.continued k) :
    ∃ r : ℚ, r ≤ -1 ∧ k = (r : ℂ) := by
  obtain ⟨r, _, hr⟩ := D.pole hk
  refine ⟨r, ?_, hr⟩
  by_contra! h
  apply hk
  apply (D.strip hD _).1
  rw [hr, Complex.ratCast_re]
  exact_mod_cast h

/-- Uniqueness on punctured neighborhoods follows just from agreement
with the separated integral in its initial half-plane. -/
theorem unique (D : Expansion) {F : ℂ → ℂ}
    (hM : Meromorphic F) (h : ∀ k : ℂ, 0 < k.re → F k = D.original k) (a : ℂ) :
    ∀ᶠ k in 𝓝[≠] a, F k = D.continued k := by
  have hz : ∀ k : ℂ, 3 < k.re → F k - D.continued k = 0 := by
    intro k hk
    rw [h k (by linarith), D.agreement (by linarith), sub_self]
  exact (Laurent.continueFromHalfPlane
    (f := fun k => F k - D.continued k) (fun z => (hM z).sub (D.meromorphic z)) hz a).mono
    fun _ he => sub_eq_zero.mp he

end Expansion

/-- The same exponent 4 works simultaneously on all scalar pairings.
No assumption about a common number of summands is needed. -/
theorem regularizes {T : Type*} (D : T → Expansion) (k : ℂ) :
    ∃ U : T → ℂ → ℂ, Laurent.Regularizes k 4 (fun ψ => (D ψ).continued) U := by
  have h := fun ψ => (D ψ).clears k
  unfold Clears at h
  choose U ha he using h
  exact ⟨U, ha, he⟩

/-- For separated test pairings the right-half-plane operator identity
extends to every punctured parameter germ without a meromorphy hypothesis. -/
theorem continue_equation {T : Type*} (D : T → Expansion) (a : ℂ) (d : ℕ)
    (L : ℕ → T → T)
    (h : ∀ φ, ∀ k : ℂ, 3 < k.re →
      Laurent.residual a d L (fun ψ => (D ψ).original) φ k = 0)
    (φ : T) (z : ℂ) :
    ∀ᶠ k in 𝓝[≠] z, Laurent.residual a d L (fun ψ => (D ψ).continued) φ k = 0 := by
  refine Laurent.continueEquation (fun ψ => (D ψ).meromorphic) ?_ φ z
  intro ψ k hk
  simpa only [Laurent.residual, Expansion.agreement _ (show 0 < k.re by linarith)]
    using h ψ k hk

end Cue.Resolved
