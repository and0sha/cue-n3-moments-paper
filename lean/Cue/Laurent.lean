import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The parameter argument of Theorem 3.1

We work weakly, with arbitrary tests. A distribution is evaluated on a test
before analytic continuation in the complex parameter. The output is the
equation of punctured germs, its specialization at regular parameters, and
the homogeneous and inhomogeneous identities at a pole.

The analytic inputs are explicit hypotheses. In particular this file does
not assume a pointwise equation at a pole. The Bernstein–Gel'fand theorem
providing the continuation of the Haar pairings is outside this file.
-/

open Filter Set Function
open scoped Topology

noncomputable section

namespace Cue.Laurent

/-- A meromorphic pairing which vanishes in the right half-plane of
the integration-by-parts proof has zero germ at every complex parameter.
At the centre of the germ its literal function value is immaterial. -/
theorem continueFromHalfPlane {f : ℂ → ℂ} (hf : Meromorphic f)
    (h : ∀ k : ℂ, 3 < k.re → f k = 0) (a : ℂ) :
    ∀ᶠ k in 𝓝[≠] a, f k = 0 := by
  let S : Set ℂ := {x | ∀ᶠ k in 𝓝[≠] x, f k = 0}
  have hc : Sᶜ = {x | ∀ᶠ k in 𝓝[≠] x, f k ≠ 0} := by
    ext x
    change (¬ ∀ᶠ k in 𝓝[≠] x, f k = 0) ↔ ∀ᶠ k in 𝓝[≠] x, f k ≠ 0
    constructor
    · exact (hf x).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    · intro hn hz
      obtain ⟨k, hk, hk'⟩ := (hn.and hz).exists
      exact hk hk'
  have hcl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, hc]
      exact isOpen_setOf_eventually_nhdsWithin
    · exact isOpen_setOf_eventually_nhdsWithin
  have h₄ : ∀ᶠ k in 𝓝 (4 : ℂ), 3 < k.re := by
    apply Complex.continuous_re.continuousAt.tendsto.eventually
    apply lt_mem_nhds
    rw [Complex.re_ofNat]
    norm_num
  have hu := hcl.eq_univ ⟨4, (h₄.mono h).filter_mono nhdsWithin_le_nhds⟩
  change a ∈ S
  rw [hu]
  exact mem_univ _

/-- If the pairing is analytic at the centre, its actual value is zero. -/
theorem regularValue {f : ℂ → ℂ} (hf : Meromorphic f)
    (h : ∀ k : ℂ, 3 < k.re → f k = 0) {a : ℂ} (ha : AnalyticAt ℂ f a) :
    f a = 0 :=
  (ha.frequently_zero_iff_eventually_zero.mp
    (continueFromHalfPlane hf h a).frequently).self_of_nhds

/-- The coefficient of order n at a, computed by iterated divided difference. -/
def coeff (a : ℂ) (n : ℕ) (f : ℂ → ℂ) : ℂ := ((swap dslope a)^[n] f) a

/-- The definition agrees with mathlib's analytic power series coefficients. -/
theorem coeff_eq {a : ℂ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p a) (n : ℕ) :
    coeff a n f = p.coeff n := by
  have he : (FormalMultilinearSeries.fslope^[n] p).coeff 0 = coeff a n f :=
    (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
  rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add] at he
  exact he.symm

private theorem coeff_add {a : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) (n : ℕ) :
    coeff a n (fun z => f z + g z) = coeff a n f + coeff a n g := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  change coeff a n (f + g) = _
  rw [coeff_eq (hp.add hq), coeff_eq hp, coeff_eq hq]
  rfl

private theorem coeff_vanish {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a)
    (h : ∀ᶠ z in 𝓝[≠] a, f z = 0) (n : ℕ) : coeff a n f = 0 := by
  have h₁ := hf.frequently_zero_iff_eventually_zero.mp h.frequently
  obtain ⟨p, hp⟩ := hf
  rw [coeff_eq hp, hp.locally_zero_iff.mp h₁]
  rfl

private theorem dslope_mul {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) :
    dslope (fun z => (z - a) * f z) a = f := by
  have ht : AnalyticAt ℂ (fun z => (z - a) * f z) a :=
    (analyticAt_id.sub analyticAt_const).mul hf
  have hd : ContinuousAt (dslope (fun z => (z - a) * f z) a) a :=
    continuousAt_dslope_same.mpr ht.differentiableAt
  have he : dslope (fun z => (z - a) * f z) a =ᶠ[𝓝[≠] a] f := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact dslope_sub_smul_of_ne f hz
  funext z
  by_cases hz : z = a
  · subst z
    exact ((hd.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hf.continuousAt).mp he).eq_of_nhds
  · exact dslope_sub_smul_of_ne f hz

private theorem coeff_shift {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a)
    (n j : ℕ) :
    coeff a n (fun z => (z - a)^j * f z) = if j ≤ n then coeff a (n-j) f else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => simp [coeff]
    | succ n =>
      have ht : AnalyticAt ℂ (fun z => (z - a)^j * f z) a :=
        ((analyticAt_id.sub analyticAt_const).pow j).mul hf
      simp only [pow_succ', mul_assoc, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      unfold coeff
      rw [Function.iterate_succ_apply]
      change ((swap dslope a)^[n] (dslope (fun z => (z - a) * ((z - a)^j * f z)) a)) a = _
      rw [dslope_mul ht]
      exact ih n

private theorem coeff_sum {a : ℂ} {g : ℕ → ℂ → ℂ} (hg : ∀ j, AnalyticAt ℂ (g j) a)
    (n d : ℕ) : AnalyticAt ℂ (fun z => ∑ j ∈ Finset.range d, g j z) a ∧
    coeff a n (fun z => ∑ j ∈ Finset.range d, g j z) =
      ∑ j ∈ Finset.range d, coeff a n (g j) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨analyticAt_const, coeff_vanish analyticAt_const (Eventually.of_forall fun _ => rfl) n⟩
  | succ d ih =>
    simp only [Finset.sum_range_succ]
    exact ⟨ih.1.add (hg d), (coeff_add ih.1 (hg d) n).trans (congrArg (· + _) ih.2)⟩

/-- The paired residual for an operator of degree at most d expanded about a.
For the manuscript, `d = 10` is sufficient and `L j` is the transpose of
the j-th parameter coefficient. A pairing `M ψ k` is a scalar. -/
def residual {T : Type*} (a : ℂ) (d : ℕ) (L : ℕ → T → T)
    (M : T → ℂ → ℂ) (φ : T) (k : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d+1), (k-a)^j * M (L j φ) k

variable {T : Type*} {L : ℕ → T → T} {a : ℂ} {d m : ℕ} {M U : T → ℂ → ℂ}

/-- A polynomial operator preserves weak meromorphy after evaluation on any test. -/
theorem meromorphicResidual (hM : ∀ ψ, Meromorphic (M ψ)) (φ : T) :
    Meromorphic (residual a d L M φ) := by
  intro x
  unfold residual
  apply MeromorphicAt.fun_sum
  intro j
  exact (((analyticAt_id.sub analyticAt_const).pow j).meromorphicAt).mul (hM (L j φ) x)

/-- Continuation of the weak operator equation, without deleting either
critical radius from the test space. -/
theorem continueEquation (hM : ∀ ψ, Meromorphic (M ψ))
    (h : ∀ φ, ∀ k : ℂ, 3 < k.re → residual a d L M φ k = 0) (φ : T) (x : ℂ) :
    ∀ᶠ k in 𝓝[≠] x, residual a d L M φ k = 0 :=
  continueFromHalfPlane (meromorphicResidual hM φ) (h φ) x

/-- A common weak regularization of order at most m. For order exactly m
one additionally requires some test on which `U ψ a ≠ 0`. -/
structure Regularizes (a : ℂ) (m : ℕ) (M U : T → ℂ → ℂ) : Prop where
  analytic : ∀ ψ, AnalyticAt ℂ (U ψ) a
  clears : ∀ ψ, ∀ᶠ k in 𝓝[≠] a, U ψ k = (k-a)^m * M ψ k

private theorem scale_residual (hu : Regularizes a m M U) (φ : T) :
    ∀ᶠ k in 𝓝[≠] a, residual a d L U φ k = (k-a)^m * residual a d L M φ k := by
  unfold residual
  induction d with
  | zero =>
    filter_upwards [hu.clears (L 0 φ)] with k hk
    simp [hk]
  | succ d ih =>
    filter_upwards [ih, hu.clears (L (d+1) φ)] with k hn hk
    rw [Finset.sum_range_succ, Finset.sum_range_succ
      (f := fun j => (k - a) ^ j * M (L j φ) k) (n := d + 1), hn, hk, mul_add]
    rw [mul_left_comm ((k - a) ^ (d+1))]

/-- Analytic coefficient comparison for the *actual* weak equation.
For `n ≤ d`, the coefficient of order n of the regularized residual
vanishes. With a pole of order m, `coeff a i (U ψ)` represents
the Laurent coefficient of degree i−m of the original pairing. -/
theorem compareCoefficients (hM : ∀ ψ, Meromorphic (M ψ))
    (h : ∀ φ, ∀ k : ℂ, 3 < k.re → residual a d L M φ k = 0)
    (hu : Regularizes a m M U) (φ : T) (n : ℕ) (hn : n ≤ d) :
    ∑ j ∈ Finset.range (n+1), coeff a (n-j) (U (L j φ)) = 0 := by
  let g (j : ℕ) (z : ℂ) := (z - a)^j * U (L j φ) z
  have hg : ∀ j, AnalyticAt ℂ (g j) a :=
    fun j => ((analyticAt_id.sub analyticAt_const).pow j).mul (hu.analytic (L j φ))
  have hz : ∀ᶠ k in 𝓝[≠] a, residual a d L U φ k = 0 := by
    filter_upwards [continueEquation hM h φ a, scale_residual (L := L) (d := d) hu φ]
      with k hk hs
    rw [hs, hk, mul_zero]
  have hs := coeff_sum hg n (d+1)
  have hz' : ∑ j ∈ Finset.range (d+1), coeff a n (g j) = 0 :=
    hs.2.symm.trans (coeff_vanish hs.1 hz n)
  calc
    _ = ∑ j ∈ Finset.range (n+1), coeff a n (g j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact ((coeff_shift (hu.analytic (L j φ)) n j).trans (if_pos hj')).symm
    _ = ∑ j ∈ Finset.range (d+1), coeff a n (g j) := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      have hj' : ¬j ≤ n := fun hle => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      exact (coeff_shift (hu.analytic (L j φ)) n j).trans (if_neg hj')
    _ = 0 := hz'

/-- The two identities at a pole from Theorem 3.1. In application m ≤ 4
and d = 10. The sum at the right is indexed by j = 1, …, m. -/
theorem poleAndFinitePart (hM : ∀ ψ, Meromorphic (M ψ))
    (h : ∀ φ, ∀ k : ℂ, 3 < k.re → residual a d L M φ k = 0)
    (hu : Regularizes a m M U) (hm : m ≤ d) (φ : T) :
    U (L 0 φ) a = 0 ∧
    coeff a m (U (L 0 φ)) =
      -∑ j ∈ Finset.Ico 1 (m+1), coeff a (m-j) (U (L j φ)) := by
  constructor
  · simpa [coeff] using compareCoefficients hM h hu φ 0 (Nat.zero_le d)
  · have hfin := compareCoefficients hM h hu φ m hm
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le m))] at hfin
    simp only [Finset.sum_range_one, Nat.sub_zero] at hfin
    exact eq_neg_of_add_eq_zero_left hfin

end Cue.Laurent
