import Cue.Laurent
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith

/-!
# Continuation of test pairings by a one-step shift

The construction stops as soon as the translated parameter has positive
real part. This preserves the original value even at zeros of the shift
denominator in the initial half-plane. Only punctured germs are compared
at a potential pole.
-/

noncomputable section
namespace Cue.Glue

open Filter
open scoped Topology

variable {T : Type} (A : T → ℂ → ℂ) (S : T → T) (b : ℂ → ℂ)

private def stage (f : T) : ℕ → ℂ → ℂ
  | 0, z => A f z
  | n+1, z => if 0 < z.re then A f z else stage (S f) n (z+1) / b (z+1)

private theorem stable (f : T) (n : ℕ) {z : ℂ} (hz : 0 < z.re + n) :
    stage A S b f n z = stage A S b f (n+1) z := by
  induction n generalizing f z with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hz
    simp [stage, hz]
  | succ n ih =>
    have hh : 0 < (z+1).re + n := by
      push_cast at hz
      rw [Complex.add_re, Complex.one_re]
      linarith
    change (if 0 < z.re then A f z else stage A S b (S f) n (z+1) / b (z+1)) =
      (if 0 < z.re then A f z else stage A S b (S f) (n+1) (z+1) / b (z+1))
    rw [ih (S f) hh]

private theorem stable_le (f : T) {m n : ℕ} {z : ℂ} (hz : 0 < z.re + m) (hm : m ≤ n) :
    stage A S b f m z = stage A S b f n z := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    exact ih.trans (stable A S b f j (by linarith [show (m:ℝ) ≤ j by exact_mod_cast h]))

private theorem depth (z : ℂ) : ∃ n : ℕ, 0 < z.re + n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
  exact ⟨n, by linarith⟩

def continued (f : T) (z : ℂ) := stage A S b f (depth z).choose z

private theorem evaluate (f : T) {z : ℂ} (n : ℕ) (hz : 0 < z.re + n) :
    continued A S b f z = stage A S b f n z := by
  rcases le_total (depth z).choose n with h|h
  · exact stable_le A S b f (depth z).choose_spec h
  · exact (stable_le A S b f hz h).symm

theorem agreement (f : T) (z : ℂ) (hz : 0 < z.re) :
    continued A S b f z = A f z := by
  rw [evaluate A S b f 0 (by simpa using hz), stage]

theorem step (f : T) (z : ℂ) (hz : ¬ 0 < z.re) :
    continued A S b f z = continued A S b (S f) (z+1) / b (z+1) := by
  obtain ⟨n, hn⟩ := depth (z+1)
  have hn' : 0 < z.re + ((n+1:ℕ):ℝ) := by
    rw [Complex.add_re, Complex.one_re] at hn
    push_cast
    linarith
  rw [evaluate A S b f (n+1) hn', evaluate A S b (S f) n hn, stage, if_neg hz]

variable (ha : ∀ f z, 0 < z.re → AnalyticAt ℂ (A f) z)
  (hb : Differentiable ℂ b) (hn : b 5 ≠ 0)
  (hs : ∀ f z, 3 < z.re → b (z+1) * A f z = A (S f) (z+1))

include ha hb hs in
theorem shift (f : T) (z : ℂ) (hz : 0 < z.re) :
    b (z+1) * A f z = A (S f) (z+1) := by
  let U := {w : ℂ | 0 < w.re}
  have hU : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hv : AnalyticOnNhd ℂ (fun w => w + 1) U :=
    fun _ _ => analyticAt_id.add analyticAt_const
  have hl : AnalyticOnNhd ℂ (fun w => b (w+1) * A f w) U := fun w hw =>
    ((hb.analyticAt _).comp (hv w hw)).mul (ha f w hw)
  have hr : AnalyticOnNhd ℂ (fun w => A (S f) (w+1)) U := fun w hw =>
    (ha (S f) _ (by
      rw [Complex.add_re,Complex.one_re]
      exact add_pos (show 0 < w.re from hw) zero_lt_one)).comp (hv w hw)
  have ho : ∀ᶠ w in 𝓝 (4:ℂ), 3 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr hU
    (show (4:ℂ) ∈ U by change 0 < (4:ℂ).re; norm_num) (ho.mono (hs f)) hz

include hb hn in
theorem punctured_ne (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, b (w+1) ≠ 0 := by
  have h : AnalyticOnNhd ℂ (fun w => b (w+1)) Set.univ := fun w _ =>
    (hb.analyticAt _).comp (f := fun w => w+1) (analyticAt_id.add analyticAt_const)
  apply (h z (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro he
  have hv := h.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) he
  apply hn
  simpa only [show (4:ℂ)+1=5 by norm_num] using congrFun hv (4:ℂ)

include ha hb hs in
theorem on_overlap (f : T) (z : ℂ) (he : b (z+1) ≠ 0) :
    continued A S b f z = continued A S b (S f) (z+1) / b (z+1) := by
  by_cases h : 0 < z.re
  · have hp : 0 < (z+1).re := by rw [Complex.add_re, Complex.one_re]; exact add_pos h zero_lt_one
    rw [agreement A S b f z h, agreement A S b _ _ hp, eq_div_iff he, mul_comm]
    exact shift A S b ha hb hs f z h
  exact step A S b f z h

include ha hb hn hs in
theorem meromorphic (f : T) : Meromorphic (continued A S b f) := by
  intro z
  obtain ⟨n, hn'⟩ := depth z
  induction n generalizing f z with
  | zero =>
    have hz : 0 < z.re := by simpa using hn'
    apply (ha f z hz).meromorphicAt.congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)] with w hw
    exact (agreement A S b f w hw).symm
  | succ n ih =>
    have h : 0 < (z+1).re + n := by
      push_cast at hn'
      rw [Complex.add_re, Complex.one_re]
      linarith
    have ht : AnalyticAt ℂ (fun w => w+1) z := analyticAt_id.add analyticAt_const
    have hp := (ih (S f) (z+1) h).comp_analyticAt (g := fun w => w+1) ht
    apply (hp.div ((hb.analyticAt _).comp ht).meromorphicAt).congr
    filter_upwards [punctured_ne b hb hn z] with w hw
    exact (on_overlap A S b ha hb hs f w hw).symm

theorem extend {T : Type} (A : T → ℂ → ℂ) (S : T → T) (b : ℂ → ℂ)
    (ha : ∀ f z, 0 < z.re → AnalyticAt ℂ (A f) z) (hb : Differentiable ℂ b)
    (hn : b 5 ≠ 0) (hs : ∀ f z, 3 < z.re → b (z+1) * A f z = A (S f) (z+1))
    (f : T) : ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ z : ℂ, 0 < z.re → F z = A f z :=
  ⟨continued A S b f, meromorphic A S b ha hb hn hs f, agreement A S b f⟩
end Cue.Glue
