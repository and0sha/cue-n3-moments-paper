import Cue.SharpPoles
import Cue.PowerDen
import Cue.WeylSub
import Cue.ExactPole
import Cue.TestSpace

/-!
# Meromorphic continuation for the actual three-angle Weyl integral

For each compact interval in the positive axis the same finite product
of shifts of beta clears all tests. The whole interval is treated at
once, even when it contains both walls. The power regularization below
is independent of the test. The exact common order is at most four.
-/

noncomputable section
namespace Cue.Bernstein
open ShiftIdentity (initial Tests analytic)
open SharpRec (step recurrence)
open SharpShift (beta)
open Continuation TestFamily ShiftTests Filter
open scoped Topology ContDiff

variable {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)

abbrev Domain (l r : ℝ) := Tests (-Real.log r) (-Real.log l)

theorem order (hl : 0 < l) (hlr : l ≤ r) : -Real.log r ≤ -Real.log l :=
  neg_le_neg (Real.log_le_log hl hlr)

def input (hl : 0 < l) (hlr : l ≤ r) (φ : TestSpace.space l r) : Domain l r := by
  have ht := WeylSub.test hl hlr (show Test l r φ.val from φ.property)
  have hp : Ready (-Real.log r) (-Real.log l) (fun _ => WeylSub.pull φ.val) :=
    ⟨.rad ht.1, fun _ => ht⟩
  exact ⟨_, hp.mul (Good.twist (a := fun z => -2*z) (by fun_prop))⟩

include hl hlr in
theorem original (φ : TestSpace.space l r) (z : ℂ) (hz : 0 < z.re) :
    initial (input hl hlr φ) z = TestSpace.original l r z hz φ :=
  (WeylSub.pairing hl hlr (show Test l r φ.val from φ.property) hz).symm

def linearMap (hl : 0 < l) (hlr : l ≤ r) (V : Domain l r → ℂ → ℂ)
    (ha : ∀ f g h : Domain l r, (∀ z : ℂ, 0 < z.re → initial f z = initial g z + initial h z) →
      ∀ w : ℂ, V f w = V g w + V h w)
    (hs : ∀ (f g : Domain l r) (c : ℂ), (∀ z : ℂ, 0 < z.re → initial f z = c * initial g z) →
      ∀ w : ℂ, V f w = c * V g w) : TestSpace.space l r →ₗ[ℂ] (ℂ → ℂ) where
  toFun φ := V (input hl hlr φ)
  map_add' := by
    intro φ ψ
    funext w
    apply ha _ _ _ _ w
    intro z hz
    simp only [original hl hlr _ z hz,map_add]
  map_smul' := by
    intro c φ
    funext w
    apply hs _ _ c _ w
    intro z hz
    simp only [original hl hlr _ z hz,map_smul,smul_eq_mul]

def family (hl : 0 < l) (hlr : l ≤ r) : Pairing l r :=
  TestSpace.pair (linearMap hl hlr (Glue.continued initial step beta)
    (CommonDen.add initial step beta (analytic (order hl hlr)) SharpRec.entire recurrence)
    (CommonDen.scale initial step beta (analytic (order hl hlr)) SharpRec.entire recurrence))

variable {φ : ℝ → ℂ}

theorem evaluate (h : Test l r φ) (z : ℂ) :
    (family hl hlr).eval z φ = Glue.continued initial step beta (input hl hlr ⟨φ,h⟩) z :=
  TestSpace.pair_eval _ h _

theorem extends_weyl : Extends (family hl hlr) := by
  intro φ h z hz
  rw [evaluate hl hlr h, Glue.agreement _ _ _ _ _ hz]
  exact original hl hlr _ _ hz

theorem meromorphic : WeakMeromorphic (family hl hlr) := by
  intro φ h
  simp only [evaluate hl hlr h]
  exact Glue.meromorphic initial step beta (analytic (order hl hlr)) SharpRec.entire SharpRec.nonzero
    recurrence _

/-- A uniform clearing product for every strip, with an analytic
numerator expressed as an ordinary convergent integral in Re k > 0. -/
theorem product (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) :
    (∀ᶠ w in 𝓝[≠] z, CommonDen.denom beta n w ≠ 0 ∧
      ∀ (φ : ℝ → ℂ) (h : Test l r φ), CommonDen.denom beta n w * (family hl hlr).eval w φ =
        initial (step^[n] (input hl hlr ⟨φ,h⟩)) (w+n)) ∧
    (∀ (φ : ℝ → ℂ) (h : Test l r φ), AnalyticAt ℂ
      (fun w => initial (step^[n] (input hl hlr ⟨φ,h⟩)) (w+n)) z) := by
  refine ⟨?_,fun φ h => CommonDen.numerator initial step (analytic (order hl hlr)) n z hz _⟩
  have ho : ∀ᶠ w in 𝓝 z, 0 < w.re + (n:ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hz
  filter_upwards [CommonDen.punctured beta SharpRec.entire SharpRec.nonzero n z, mem_nhdsWithin_of_mem_nhds ho]
    with w hw hne
  refine ⟨hw, ?_⟩
  intro φ h
  rw [evaluate hl hlr h]
  exact CommonDen.formula initial step beta (analytic (order hl hlr)) SharpRec.entire
    recurrence _ _ _ hne hw

theorem regular (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (hne : CommonDen.denom beta n z ≠ 0) :
    WeakAnalytic (family hl hlr) z := by
  intro φ h
  simp only [evaluate hl hlr h]
  exact CommonDen.regular initial step beta (analytic (order hl hlr)) SharpRec.entire
    recurrence _ _ hz hne _

theorem pole (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (h : ¬ WeakAnalytic (family hl hlr) z) :
    ∃ i : ℕ, i < n ∧ beta (z+i+1) = 0 := by
  by_contra! he
  exact h (regular hl hlr n z hz (Finset.prod_ne_zero_iff.mpr fun i hi => he i (Finset.mem_range.mp hi)))

theorem regularization (a : ℂ) :
    ∃ (m : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * (family hl hlr).eval z φ) := by
  obtain ⟨m,V,hv,ha,hs⟩ := PowerDen.regularize initial step beta (analytic (order hl hlr))
    SharpRec.entire SharpRec.nonzero recurrence a
  let L := linearMap hl hlr V ha hs
  refine ⟨m,TestSpace.pair L,?_,?_⟩
  · intro φ h
    simp only [TestSpace.pair_eval L h]
    exact hv.analytic (input hl hlr ⟨φ,h⟩)
  · intro φ h
    simp only [TestSpace.pair_eval L h,evaluate hl hlr h]
    exact hv.clears (input hl hlr ⟨φ,h⟩)

/-- The s operator with measure ds, as a meromorphic identity. -/
theorem eq32 (h : Test l r φ) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, (family hl hlr).eval z (Lebesgue.transpose z φ) = 0 :=
  Continuation.eq32 hl hlr h (meromorphic hl hlr) (extends_weyl hl hlr) a

/-- The leading coefficient satisfies the homogeneous equation.
In the pole case it is nonzero on some test. -/
theorem leading (a : ℂ) :
    ∃ (m : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * (family hl hlr).eval z φ) ∧
      (m = 0 ∨ ∃ φ, Test l r φ ∧ U.eval a φ ≠ 0) ∧
      ∀ φ, Test l r φ → U.eval a (Lebesgue.transpose a φ) = 0 := by
  obtain ⟨m,U,hu,he,hn⟩ := ExactPole.minimal (regularization hl hlr a)
  exact ⟨m,U,hu,he,hn,fun _ h => Continuation.leading hl hlr h
    (meromorphic hl hlr) (extends_weyl hl hlr) hu he⟩

/-- An existence theorem with no continuation or ODE assumptions. -/
theorem weyl (hl : 0 < l) (hlr : l ≤ r) :
    ∃ M : Pairing l r, WeakMeromorphic M ∧ Extends M ∧
      ∀ (a : ℂ) (φ : ℝ → ℂ), Test l r φ →
        (∀ᶠ z in 𝓝[≠] a, M.eval z (Lebesgue.transpose z φ) = 0) ∧
        (WeakAnalytic M a → M.eval a (Lebesgue.transpose a φ) = 0) :=
  ⟨family hl hlr,meromorphic hl hlr,extends_weyl hl hlr,fun a _ h =>
    ⟨eq32 hl hlr h a,Continuation.regular hl hlr h (meromorphic hl hlr) (extends_weyl hl hlr)⟩⟩


/-- Any non-analytic point is a negative quarter-integer at most −1.
This is an upper bound on the pole set, not a claim of nonvanishing. -/
theorem grid {z : ℂ} (h : ¬ WeakAnalytic (family hl hlr) z) :
    SharpPoles.Candidate z := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-z.re)
  exact SharpPoles.pole (n := n) (by
    by_contra hn'
    exact h (regular hl hlr n z (by linarith) hn'))

theorem rational {z : ℂ} (h : ¬ WeakAnalytic (family hl hlr) z) :
    ∃ q : ℚ, q ≤ -1 ∧ z = (q:ℂ) := SharpPoles.rational (grid hl hlr h)

/-- On the whole physical half-plane no denominator can vanish. -/
theorem holomorphic {z : ℂ} (hz : -1 < z.re) : WeakAnalytic (family hl hlr) z := by
  by_contra h
  exact SharpPoles.outside hz (grid hl hlr h)

theorem weak_half_plane {z : ℂ} (hz : -1 < z.re) (h : Test l r φ) :
    (family hl hlr).eval z (Lebesgue.transpose z φ) = 0 :=
  Continuation.regular hl hlr h (meromorphic hl hlr) (extends_weyl hl hlr)
    (holomorphic hl hlr hz)

theorem order_le_four (a : ℂ) :
    ∃ (m : ℕ) (U : Pairing l r), m ≤ 4 ∧ WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * (family hl hlr).eval z φ) ∧
      (m = 0 ∨ ∃ φ, Test l r φ ∧ U.eval a φ ≠ 0) ∧
      ∀ φ, Test l r φ → U.eval a (Lebesgue.transpose a φ) = 0 := by
  obtain ⟨m,U,hU,he,hn,ho⟩ := leading hl hlr a
  refine ⟨m,U,?_,hU,he,hn,ho⟩
  rcases hn with h|⟨φ,hφ,hne⟩
  · omega
  obtain ⟨n,hn⟩ := exists_nat_gt (-a.re)
  obtain ⟨hd,hg⟩ := product hl hlr n a (by linarith)
  exact SharpPoles.bound (n := n) (hU φ hφ) hne (hg φ hφ) (he φ hφ)
    (hd.mono fun _ h => h.2 φ hφ)

end Cue.Bernstein
