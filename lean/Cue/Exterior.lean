import Cue.RemoveFactor
import Cue.Outer
import Cue.Laurent
import Cue.Haar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The classical exterior equation for every complex parameter

No moving-cycle regularity assumption in k is needed outside the unit
circle. All jets have entire integrals on each compact exterior box.
Instead of interchanging the parameter derivative and six radius
derivatives, continue the fundamental theorem of calculus for two
successive jets, then recover the radius derivative from that identity.
-/

noncomputable section
namespace Cue.Exterior

open Torus ZeroLocus MeasureTheory Set Filter Complex Metric
open scoped Topology ComplexConjugate

private theorem eval_cont {X : Type*} [TopologicalSpace X]
    {K : X → ℂ} {r : X → Point} (hK : Continuous K) (hr : Continuous r) (q : Ring6) :
    Continuous (fun p => evalAt (K p) (r p) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [evalAt, Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a m ha =>
    have h (p : X) : evalAt (K p) (r p) (MvPolynomial.X m) = coordinates (K p) (r p) m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, h]
    apply ha.mul
    fin_cases m
    · exact continuous_const
    · exact (smooth_e₁ (n := 1)).continuous.comp hr
    · exact (smooth_e₂ (n := 1)).continuous.comp hr
    · exact (smooth_e₃ (n := 1)).continuous.comp hr
    · exact hK
    · exact (smooth_u (n := 1)).continuous.comp hr

private theorem eval_diff (p : Point) (q : Ring6) :
    Differentiable ℂ (fun k => evalAt k p q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [evalAt, Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact differentiable_const _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a m ha =>
    have h (k : ℂ) : evalAt k p (MvPolynomial.X m) = coordinates k p m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, h]
    apply ha.mul
    fin_cases m <;> first | exact differentiable_id | exact differentiable_const _

private theorem jet_diff {p : Point} (hp : p.1 < 0) (j : ℕ) (q : Ring6) :
    Differentiable ℂ (fun k => jet k j q p) := by
  have ha : A p * conj (A p) ≠ 0 := mul_ne_zero (A_ne hp) (by simpa using A_ne hp)
  intro z
  exact (((differentiableAt_const (Δ p ^ 2 / e₃ p ^ 2)).mul
    (differentiableAt_id.const_cpow (Or.inl ha))).mul (eval_diff p q z)).div_const _

private theorem jet_cont {X : Type*} [TopologicalSpace X]
    {K : X → ℂ} {r : X → Point} (hK : Continuous K) (hr : Continuous r) (j : ℕ) (q : Ring6)
    {x : X} (hx : (r x).1 < 0) :
    ContinuousAt (fun y => jet (K y) j q (r y)) x := by
  have hA := (smooth_A (n := 1)).continuous.comp hr
  have hc : ContinuousAt (fun y => (normSq (A (r y)) : ℂ) ^ (K y)) x :=
    (continuousAt_ofReal_cpow _ _ (.inr (normSq_pos.mpr (A_ne hx)).ne')).comp
      (f := fun y => (normSq (A (r y)), K y))
      (((continuous_normSq.comp hA).prodMk hK).continuousAt)
  have hΔ := (smooth_Δ (n := 1)).continuous.comp hr
  have he := (smooth_e₃ (n := 1)).continuous.comp hr
  have hconj : Continuous (fun y => conj (A (r y))) := continuous_conj.comp hA
  simp only [jet, weight, mul_conj, B_conj]
  apply ContinuousAt.div
  · exact ((((hΔ.pow 2).continuousAt.div (he.pow 2).continuousAt
      (pow_ne_zero _ (e₃_ne _))).mul hc).mul (eval_cont hK hr q).continuousAt)
  · exact ((he.mul hconj).pow j).continuousAt
  · exact pow_ne_zero _ (mul_ne_zero (e₃_ne _) (by simpa using A_ne hx))

/-- Holomorphy for the angular cube and for a compact radial interval
times the cube, proved by a common estimate on any compact exterior set. -/
theorem box_analytic {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {r : X → Point} (hr : Continuous r)
    (he : ∀ x ∈ S, (r x).1 < 0) (j : ℕ) (q : Ring6) (k : ℂ) :
    AnalyticAt ℂ (fun z => ∫ x in S, jet z j q (r x) ∂μ) k := by
  have hF : ContinuousOn (fun p : ℂ × X => jet p.1 j q (r p.2)) (closedBall k 1 ×ˢ S) :=
    fun p hp => (jet_cont continuous_fst (hr.comp continuous_snd) j q (he _ hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall k 1).prod hS).exists_bound_of_continuousOn hF
  have hm (z : ℂ) : AEStronglyMeasurable (fun x => jet z j q (r x)) (μ.restrict S) :=
    ContinuousOn.aestronglyMeasurable
      (fun x hx => (jet_cont (continuous_const (y := z)) hr j q (he _ hx)).continuousWithinAt)
      hS.measurableSet
  refine Outer.analytic_integral (U := ball k 1) isOpen_ball hm
    (integrableOn_const (C := C) hS.measure_lt_top.ne) ?_ ?_ k (mem_ball_self zero_lt_one)
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (jet_diff (he x hx) j q).differentiableOn
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx z hz
    exact hC (z,x) ⟨ball_subset_closedBall hz, hx⟩

/-- Integrated Euler jets of the actual angular integrand. -/
def J (i : ℕ) (k : ℂ) := integrate (jet k i (Period.q 1 Period.k i).denote)

theorem jet_analytic {t : ℝ} (ht : t < 0) (i : ℕ) (k : ℂ) :
    AnalyticAt ℂ (fun z => J i z t) k :=
  box_analytic (μ := volume) cube_compact (r := fun a => (t,a))
    (continuous_const.prodMk continuous_id) (fun _ _ => ht) i (Period.q 1 Period.k i).denote k

private theorem integral_analytic_le {a b : ℝ} (hab : a ≤ b) (hb : b < 0) (i : ℕ) (k : ℂ) :
    AnalyticAt ℂ (fun z => ∫ x in a..b, J i z x) k := by
  let q := (Period.q 1 Period.k i).denote
  have hS := (isCompact_Icc (a := a) (b := b)).prod cube_compact
  have he : ∀ p ∈ Icc a b ×ˢ cube, (p : Point).1 < 0 :=
    fun _ hp => lt_of_le_of_lt hp.1.2 hb
  have hz (z : ℂ) : IntegrableOn (jet z i q) (Icc a b ×ˢ cube) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact hS (fun p hp =>
      (jet_cont (continuous_const (y := z)) continuous_id i q (he _ hp)).continuousWithinAt)
  have ht := box_analytic (μ := volume.prod volume) hS (r := id) continuous_id he i q k
  simp only [id_eq, setIntegral_prod _ (hz _)] at ht
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact ht

theorem integral_analytic {a b : ℝ} (ha : a < 0) (hb : b < 0) (i : ℕ) (k : ℂ) :
    AnalyticAt ℂ (fun z => ∫ x in a..b, J i z x) k := by
  rcases le_total a b with h|h
  · exact integral_analytic_le h hb i k
  · simp_rw [intervalIntegral.integral_symm b a]
    exact (integral_analytic_le h ha i k).neg

theorem jet_continuous {t : ℝ} (ht : t < 0) (i : ℕ) (k : ℂ) :
    ContinuousAt (J i k) t := by
  let m : Point → Point := fun p => (min p.1 (t/2), p.2)
  have hm : Continuous m := (continuous_fst.min continuous_const).prodMk continuous_snd
  have hn (p : Point) : (m p).1 < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let q := (Period.q 1 Period.k i).denote
  have hj : Continuous (fun p : Point => jet k i q (m p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      jet_cont (continuous_const (y := k)) hm i q (hn p)
  apply (continuous_integral cube_compact hj).continuousAt.congr
  filter_upwards [gt_mem_nhds (show t < t/2 by linarith)] with x hx
  simp only [m, min_eq_left (le_of_lt hx)]
  rfl

/-- Continue the integral form of one derivative step in k. Each of the
three functions of k in this equation is entire. -/
theorem jet_interval {a b : ℝ} (ha : a < 0) (hb : b < 0)
    {j : ℕ} (hj : j ≤ 5) (k : ℂ) :
    (∫ t in a..b, J (j+1) k t) = J j k b - J j k a := by
  let f : ℂ → ℂ := fun z => (∫ t in a..b, J (j+1) z t) - (J j z b - J j z a)
  have hf (z : ℂ) : AnalyticAt ℂ f z :=
    (integral_analytic ha hb (j+1) z).sub ((jet_analytic hb j z).sub (jet_analytic ha j z))
  apply sub_eq_zero.mp
  apply Laurent.regularValue (f := f) (fun z => (hf z).meromorphicAt) _ (hf k)
  intro z hz
  apply sub_eq_zero.mpr
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => euler_step hz hj t)
    ((jet_integral_contDiff hz (Nat.succ_le_succ hj) _).continuous.intervalIntegrable a b)

/-- Recover the classical derivative for arbitrary complex k, without
differentiating an analytically continued equality in the radius. -/
theorem jet_step {t : ℝ} (ht : t < 0) {j : ℕ} (hj : j ≤ 5) (k : ℂ) :
    HasDerivAt (J j k) (J (j+1) k t) t := by
  have hm : StronglyMeasurableAtFilter (J (j+1) k) (𝓝 t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter (isOpen_Iio (a := (0 : ℝ)))
      (fun x hx => jet_continuous hx (j+1) k) t ht
  have hd := intervalIntegral.integral_hasDerivAt_right (a := t) IntervalIntegrable.refl hm
    (jet_continuous ht (j+1) k)
  apply (hd.add_const (J j k t)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with x hx
  simp only [jet_interval ht hx hj k, sub_add_cancel]

theorem euler_exterior {t : ℝ} (ht : t < 0) {i : ℕ} (hi : i ≤ 6) (k : ℂ) :
    iteratedDeriv i (integrate (weight k)) t = J i k t := by
  induction i generalizing t with
  | zero =>
    have he : jet k 0 (Period.q 1 Period.k 0).denote = weight k := by
      funext p
      simp [jet, Period.q]
    rw [iteratedDeriv_zero, J, he]
  | succ i ih =>
    have h : iteratedDeriv i (integrate (weight k)) =ᶠ[𝓝 t] J i k := by
      filter_upwards [gt_mem_nhds ht] with x hx
      exact ih hx (by omega)
    rw [iteratedDeriv_succ, h.deriv_eq]
    exact (jet_step ht (by omega) k).deriv

/-- On the entire exterior half-line the Euler equation extends to
every complex parameter, including negative integers. -/
theorem equation
    (h : ∀ z : ℂ, 3 < z.re → ∀ t : ℝ,
      ∑ i ∈ Finset.range 7, Gauge.p z i (Complex.exp t) *
        iteratedDeriv i (integrate (weight z)) t = 0)
    (k : ℂ) {t : ℝ} (ht : t < 0) :
    ∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) *
      iteratedDeriv i (integrate (weight k)) t = 0 := by
  let f : ℂ → ℂ := fun z => ∑ i ∈ Finset.range 7,
    evalAt z (t,0) Input.P[i]!.denote * J i z t
  have hf (z : ℂ) : AnalyticAt ℂ f z := by
    unfold f
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact
      ((eval_diff (t,0) Input.P[i]!.denote).analyticAt z).mul (jet_analytic ht i z)
  have he (z : ℂ) : ∑ i ∈ Finset.range 7, Gauge.p z i (Complex.exp t) *
      iteratedDeriv i (integrate (weight z)) t = f z := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [euler_exterior ht (Nat.le_of_lt_succ hlt), eval_P z (t,0) i hlt]
    rfl
  rw [he]
  exact Laurent.regularValue (fun z => (hf z).meromorphicAt)
    (fun z hz => (he z).symm.trans (h z hz t)) (hf k)

/-- Consecutive jets give the classical regularity in log radius,
without differentiating a priori singular expressions. -/
theorem jet_contDiff {i n : ℕ} (hi : i+n ≤ 6) (k : ℂ) :
    ContDiffOn ℝ n (J i k) (Iio 0) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (jet_continuous ht i k).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    have hs (t : ℝ) (ht : t < 0) := jet_step (j := i) ht (by omega) k
    refine ⟨fun t ht => (hs t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (i := i+1) (by omega)).congr (fun t ht => (hs t ht).deriv)

theorem moment_six (k : ℂ) {t : ℝ} (ht : t < 0) :
    ContDiffAt ℝ 6 (fun x => Haar.moment x k) t := by
  have h : ContDiffOn ℝ 6 (integrate (weight k)) (Iio 0) := by
    have he : jet k 0 (Period.q 1 Period.k 0).denote = weight k := by
      funext p
      simp [jet, Period.q]
    simpa only [J, he, Nat.cast_ofNat] using
      jet_contDiff (i := 0) (n := 6) (by decide) k
  simp_rw [Haar.moment_eq_weight]
  exact contDiffAt_const.mul (h.contDiffAt (isOpen_Iio.mem_nhds ht))

end Cue.Exterior
