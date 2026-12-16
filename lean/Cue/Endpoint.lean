import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Meromorphic continuation of a smooth endpoint integral.

We use repeated integration by parts on (0,1), starting with the
genuine Mellin transform. This constructs a continuation on all of ℂ
without assuming its existence or the validity of a formal expansion.
-/
open MeasureTheory Set Filter Asymptotics
open scoped Topology ContDiff
noncomputable section
namespace Cue.Endpoint

def raw (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * f x

variable {f : ℝ → ℂ} {s : ℂ}

theorem raw_eq_mellin (f : ℝ → ℂ) :
    raw f = mellin ((Ioc 0 1).indicator f) := by
  funext s
  simp_rw [raw, intervalIntegral.integral_of_le zero_le_one, mellin,
    ← indicator_smul, smul_eq_mul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

theorem raw_analytic (hf : Continuous f) (hs : 0 < s.re) :
    AnalyticAt ℂ (raw f) s := by
  rw [raw_eq_mellin]
  let g := (Ioc 0 1).indicator f
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    (hf.locallyIntegrable.indicator measurableSet_Ioc).locallyIntegrableOn _
  have h₀ : g =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    simp only [neg_zero, Real.rpow_zero]
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (f 0)) := by
      refine (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht he
      exact (indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht, le_of_lt he⟩) f).symm
    exact ht.isBigO_one ℝ
  apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply mellin_differentiableAt_of_isBigO_rpow hloc _ (lt_add_one z.re) h₀ hz
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [g, indicator_of_notMem (show x ∉ Ioc 0 1 from fun e => not_le.mpr hx e.2)]
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs

theorem raw_parts (hf : ContDiff ℝ ∞ f) (hs : 0 < s.re) :
    raw f s = (f 1 - raw (deriv f) (s + 1)) / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hd := (contDiff_infty_iff_deriv.mp hf)
  have hc := Complex.continuous_ofReal_cpow_const hs
  have hi : IntervalIntegrable (fun x : ℝ => s * (x : ℂ) ^ (s - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_cpow' (by
      rw [Complex.sub_re, Complex.one_re]; linarith : -1 < (s - 1).re)).const_mul s
  have hj := hd.2.continuous.intervalIntegrable (0 : ℝ) 1 (μ := volume)
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hc.continuousOn hf.continuous.continuousOn
    (fun x hx => hasDerivAt_ofReal_cpow_const (by
      rw [min_eq_left zero_le_one] at hx
      exact ne_of_gt hx.1) hs0)
    (fun x _ => (hd.1 x).hasDerivAt) hi hj
  rw [intervalIntegral.integral_add (hi.mul_continuousOn hf.continuous.continuousOn)
    ((hc.intervalIntegrable 0 1).mul_continuousOn hd.2.continuous.continuousOn),
    Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hs0,
    one_mul, zero_mul, sub_zero] at h
  simp only [mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [eq_div_iff hs0, mul_comm, eq_sub_iff_add_eq, raw, raw, add_sub_cancel_right]
  exact h

/-- The n-step integration-by-parts formula. -/
def stage (f : ℝ → ℂ) : ℕ → ℂ → ℂ
  | 0, z => raw f z
  | n+1, z => (f 1 - stage (deriv f) n (z + 1)) / z

private theorem stable (hf : ContDiff ℝ ∞ f) {n : ℕ} (hs : 0 < s.re + n) :
    stage f n s = stage f (n+1) s := by
  induction n generalizing f s with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hs
    exact raw_parts hf hs
  | succ n ih =>
    change (f 1 - stage (deriv f) n (s+1)) / s = (f 1 - stage (deriv f) (n+1) (s+1)) / s
    rw [ih (contDiff_infty_iff_deriv.mp hf).2]
    simp only [Complex.add_re, Complex.one_re]
    push_cast at hs
    linarith

private theorem stable_le (hf : ContDiff ℝ ∞ f) {m n : ℕ} (hs : 0 < s.re + m) (hm : m ≤ n) :
    stage f m s = stage f n s := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    exact ih.trans (stable hf (by linarith [show (m:ℝ) ≤ i by exact_mod_cast hi]))

private theorem depth (s : ℂ) : ∃ n : ℕ, 0 < s.re + n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
  exact ⟨n, by linarith⟩

/-- The value at a pole is irrelevant. The germ is taken on punctured neighborhoods. -/
def ac (f : ℝ → ℂ) (s : ℂ) := stage f (depth s).choose s

theorem ac_stage (hf : ContDiff ℝ ∞ f) {n : ℕ} (hs : 0 < s.re + n) :
    ac f s = stage f n s := by
  rcases le_total (depth s).choose n with h|h
  · exact stable_le hf (depth s).choose_spec h
  · exact (stable_le hf hs h).symm

theorem ac_eq_raw (hf : ContDiff ℝ ∞ f) (hs : 0 < s.re) : ac f s = raw f s :=
  ac_stage hf (n := 0) (by simpa)

theorem ac_parts (hf : ContDiff ℝ ∞ f) (s : ℂ) :
    ac f s = (f 1 - ac (deriv f) (s + 1)) / s := by
  obtain ⟨n, hn⟩ := depth (s + 1)
  rw [ac_stage (contDiff_infty_iff_deriv.mp hf).2 hn, ac_stage hf (n := n+1), stage]
  simp only [Complex.add_re, Complex.one_re] at hn
  push_cast
  linarith

theorem ac_pos (hf : ContDiff ℝ ∞ f) (hs : 0 < s.re) :
    AnalyticAt ℂ (ac f) s := by
  apply (raw_analytic hf.continuous hs).congr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact (ac_eq_raw hf hz).symm

theorem ac_meromorphic (hf : ContDiff ℝ ∞ f) : Meromorphic (ac f) := by
  intro s
  obtain ⟨n, hn⟩ := depth s
  induction n generalizing f s with
  | zero => exact (ac_pos hf (by simpa using hn)).meromorphicAt
  | succ n ih =>
    have h := ih (f := deriv f) (s := s+1) (contDiff_infty_iff_deriv.mp hf).2 (by
      push_cast at hn; simp only [Complex.add_re, Complex.one_re]; linarith)
    rw [funext (ac_parts hf)]
    exact (analyticAt_const.meromorphicAt.sub (h.comp_analyticAt
      (g := fun z => z + 1) (analyticAt_id.add analyticAt_const))).div analyticAt_id.meromorphicAt

/-- Every possible pole is a nonpositive integer. -/
theorem ac_regular (hf : ContDiff ℝ ∞ f) (hs : ∀ n : ℕ, s + n ≠ 0) :
    AnalyticAt ℂ (ac f) s := by
  obtain ⟨n, hn⟩ := depth s
  induction n generalizing f s with
  | zero => exact ac_pos hf (by simpa using hn)
  | succ n ih =>
    have h := ih (f := deriv f) (s := s+1) (contDiff_infty_iff_deriv.mp hf).2
      (by intro j; rw [show s + 1 + (j:ℂ) = s + ↑(j+1) by push_cast; ring]; exact hs _) (by
        push_cast at hn; simp only [Complex.add_re, Complex.one_re]; linarith)
    rw [funext (ac_parts hf)]
    exact (analyticAt_const.sub (h.comp (f := fun z => z + 1)
      (analyticAt_id.add analyticAt_const))).div analyticAt_id (by simpa using hs 0)

/-- A punctured germ with at most a simple pole and the specified residue.
The witness is an analytic extension of the cleared expression. -/
def HasResidue (F : ℂ → ℂ) (a c : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = c ∧
    ∀ᶠ z in 𝓝[≠] a, g z = (z-a) * F z

variable {F G : ℂ → ℂ} {a b c : ℂ}

theorem zero_residue (h : AnalyticAt ℂ F a) : HasResidue F a 0 :=
  ⟨_, (analyticAt_id.sub analyticAt_const).mul h, by simp, Eventually.of_forall fun _ => rfl⟩

theorem HasResidue.add (h : HasResidue F a b) (h' : HasResidue G a c) :
    HasResidue (fun z => F z + G z) a (b+c) := by
  obtain ⟨g,hg,hb,he⟩ := h
  obtain ⟨g',hg',hc,he'⟩ := h'
  refine ⟨_, hg.add hg', by simp [hb, hc], ?_⟩
  filter_upwards [he, he'] with z hz hz'
  simp [hz, hz', mul_add]

theorem HasResidue.unique (h : HasResidue F a b) (h' : HasResidue F a c) : b = c := by
  obtain ⟨g,hg,hb,he⟩ := h
  obtain ⟨g',hg',hc,he'⟩ := h'
  have eq := (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hg'.continuousAt).mp (by filter_upwards [he, he'] with z hz hz'; exact hz.trans hz'.symm)
  exact hb.symm.trans (eq.eq_of_nhds.trans hc)

theorem residue_zero (hf : ContDiff ℝ ∞ f) : HasResidue (ac f) 0 (f 0) := by
  have hd := contDiff_infty_iff_deriv.mp hf
  have hh : AnalyticAt ℂ (fun z => ac (deriv f) (z+1)) 0 :=
    (ac_pos hd.2 (s := 0+1) (by simp)).comp (f := fun z => z+1)
      (analyticAt_id.add analyticAt_const)
  refine ⟨fun z => f 1 - ac (deriv f) (z+1), analyticAt_const.sub hh, ?_, ?_⟩
  · change f 1 - ac (deriv f) (0+1) = _
    rw [zero_add, ac_eq_raw hd.2 (by simp), raw]
    simp only [sub_self, Complex.cpow_zero, one_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd.1 x)
      (hd.2.continuous.intervalIntegrable _ _)]
    abel
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [ac_parts hf z, sub_zero, mul_div_cancel₀ _ (show z ≠ 0 from hz)]

theorem residue_nonpos (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    HasResidue (ac f) (-↑n) ((deriv^[n] f) 0 / (n.factorial : ℂ)) := by
  induction n generalizing f with
  | zero => simpa using residue_zero hf
  | succ n ih =>
    obtain ⟨g,hg,hb,he⟩ := ih (contDiff_infty_iff_deriv.mp hf).2
    let a : ℂ := -↑(n+1)
    have ane : a ≠ 0 := by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hae : a + 1 = -(n : ℂ) := by unfold a; push_cast; ring
    have ha : AnalyticAt ℂ (fun z => g (z+1)) a := by
      rw [← hae] at hg
      exact hg.comp (f := fun z => z+1) (analyticAt_id.add analyticAt_const)
    refine ⟨fun z => ((z-a) * f 1 - g (z+1)) / z,
      (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).sub ha).div analyticAt_id ane, ?_, ?_⟩
    · change ( (a-a) * f 1 - g (a+1)) / a = _
      rw [sub_self, zero_mul, zero_sub, hae, hb, Function.iterate_succ_apply, Nat.factorial_succ]
      unfold a
      push_cast
      rw [neg_div_neg_eq, div_div, mul_comm]
    · have ht : Tendsto (fun z => z + 1) (𝓝[≠] a) (𝓝[≠] (-(n:ℂ))) := by
        rw [← hae]
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨(continuousAt_id.add continuousAt_const).continuousWithinAt.tendsto, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact fun eq => (show z ≠ a from hz) (add_right_cancel eq)
      filter_upwards [ht.eventually he] with z hz
      change ((z-a) * f 1 - g (z+1)) / z = (z-a) * ac f z
      rw [hz, ← hae, ac_parts hf z, ← mul_div_assoc]
      ring

end Cue.Endpoint
