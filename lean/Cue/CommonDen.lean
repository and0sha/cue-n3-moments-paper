import Cue.Glue

/-!
# Common local denominators for the Weyl shift

Finite products of translates of a single entire function clear the
continued pairings on each translated half-plane. The product and the
punctured neighborhood are independent of the test.
-/

noncomputable section
namespace Cue.CommonDen

open Filter Glue
open scoped Topology

def denom (b : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ∏ i ∈ Finset.range n, b (z + i + 1)

theorem succ (b : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    denom b (n+1) z = denom b n (z+1) * b (z+1) := by
  rw [denom, Finset.prod_range_succ', denom]
  simp only [Nat.cast_succ, Nat.cast_zero, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show z + ((i:ℂ)+1) = z+1+i by ring]

variable {T : Type} (A : T → ℂ → ℂ) (S : T → T) (b : ℂ → ℂ)
  (ha : ∀ f z, 0 < z.re → AnalyticAt ℂ (A f) z)
  (hb : Differentiable ℂ b) (hn : b 5 ≠ 0)
  (hs : ∀ f z, 3 < z.re → b (z+1) * A f z = A (S f) (z+1))

include hb in
theorem entire (n : ℕ) : Differentiable ℂ (denom b n) := by
  induction n with
  | zero =>
    rw [show denom b 0 = fun _ => 1 by funext; simp [denom]]
    exact differentiable_const _
  | succ n ih =>
    simp_rw [funext (succ b n)]
    exact (ih.comp (differentiable_id.add_const 1)).mul (hb.comp (differentiable_id.add_const 1))

include hb hn in
theorem punctured (n : ℕ) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, denom b n w ≠ 0 := by
  induction n generalizing z with
  | zero => simp [denom]
  | succ n ih =>
    have ht : Tendsto (fun w : ℂ => w+1) (𝓝[≠] z) (𝓝[≠] (z+1)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(show ContinuousAt (fun w : ℂ => w+1) z by fun_prop).continuousWithinAt.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun he => hw (add_right_cancel he)
    filter_upwards [ht.eventually (ih (z+1)), punctured_ne b hb hn z] with w hw hw'
    rw [succ]
    exact mul_ne_zero hw hw'

include ha hb hs in
theorem formula (f : T) (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (h : denom b n z ≠ 0) :
    denom b n z * continued A S b f z = A (S^[n] f) (z+n) := by
  induction n generalizing f z with
  | zero =>
    have hp : 0 < z.re := by simpa using hz
    simp [agreement A S b f z hp, denom]
  | succ n ih =>
    rw [succ] at h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have hp : 0 < (z+1).re + n := by
      push_cast at hz
      rw [Complex.add_re, Complex.one_re]
      linarith
    rw [succ, on_overlap A S b ha hb hs f z h₂, mul_assoc, mul_div_cancel₀ _ h₂,
      ih (S f) (z+1) hp h₁, Function.iterate_succ_apply, Nat.cast_succ,
      show z + ((n:ℂ)+1) = z+1+n by ring]

include ha in
theorem numerator (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (f : T) :
    AnalyticAt ℂ (fun w => A (S^[n] f) (w+n)) z := by
  have hp : 0 < (z + n).re := by simpa
  exact (ha _ _ hp).comp (f := fun w : ℂ => w+n) (analyticAt_id.add analyticAt_const)

private theorem nearby (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) :
    ∀ᶠ w in 𝓝 z, 0 < w.re + (n:ℝ) :=
  (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hz

include ha hb hs in
theorem regular (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (h : denom b n z ≠ 0) (f : T) :
    AnalyticAt ℂ (continued A S b f) z := by
  have hd := (entire b hb n).analyticAt z
  apply ((numerator A S ha n z hz f).div hd h).congr
  filter_upwards [nearby n z hz, hd.continuousAt.eventually_ne h] with w hw hw'
  exact ((eq_div_iff hw').mpr ((mul_comm _ _).trans (formula A S b ha hb hs f n w hw hw'))).symm

include ha hb hs in
/-- Any failure of analyticity occurs at a backward translate of a
zero of b. Only finitely many translates are needed on a half-plane. -/
theorem candidate (n : ℕ) (z : ℂ) (hz : 0 < z.re + n) (f : T)
    (h : ¬ AnalyticAt ℂ (continued A S b f) z) :
    ∃ i : ℕ, i < n ∧ b (z+i+1) = 0 := by
  by_contra! he
  apply h
  exact regular A S b ha hb hs n z hz
    (Finset.prod_ne_zero_iff.mpr fun i hi => he i (Finset.mem_range.mp hi)) f

include ha hb hn hs in
theorem common (z : ℂ) :
    ∃ n : ℕ, 0 < z.re + n ∧ Differentiable ℂ (denom b n) ∧
      (∀ᶠ w in 𝓝[≠] z, denom b n w ≠ 0 ∧ ∀ f : T,
        denom b n w * continued A S b f w = A (S^[n] f) (w+n)) ∧
      (∀ w : ℂ, 0 < w.re + n → ∀ f : T, AnalyticAt ℂ (fun u => A (S^[n] f) (u+n)) w) ∧
      (denom b n z ≠ 0 → ∀ f : T, AnalyticAt ℂ (continued A S b f) z) := by
  obtain ⟨n, hn'⟩ := exists_nat_gt (-z.re)
  have hp : 0 < z.re + n := by linarith
  refine ⟨n, hp, entire b hb n, ?_, numerator A S ha n, regular A S b ha hb hs n z hp⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (nearby n z hp), punctured b hb hn n z]
    with w hw hw'
  exact ⟨hw', fun f => formula A S b ha hb hs f n w hw hw'⟩

include ha hb hs in
private theorem transfer (f g h : T) (c d : ℂ)
    (he : ∀ z : ℂ, 0 < z.re → A f z = c * A g z + d * A h z) (z : ℂ) (hz : 0 < z.re) :
    A (S f) z = c * A (S g) z + d * A (S h) z := by
  let U := {w : ℂ | 0 < w.re}
  have hU : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hl : AnalyticOnNhd ℂ (A (S f)) U := fun w hw => ha _ w hw
  have hr : AnalyticOnNhd ℂ (fun w => c * A (S g) w + d * A (S h) w) U :=
    fun w hw => (analyticAt_const.mul (ha _ w hw)).add (analyticAt_const.mul (ha _ w hw))
  have ho : ∀ᶠ w in 𝓝 (5:ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr hU
    (show (5:ℂ) ∈ U by change 0 < (5:ℂ).re; norm_num) ?_ hz
  filter_upwards [ho] with w hw
  have hm : 0 < (w-1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hm' (u : T) : b w * A u (w-1) = A (S u) w := by
    simpa using shift A S b ha hb hs u (w-1) hm
  rw [← hm' f, ← hm' g, ← hm' h, he _ hm]
  ring

include ha hb hs in
/-- Identities of the pairings on the initial half-plane hold even
at the literal values of the continued functions. At a zero of a
denominator in the descent all tests receive the same zero convention. -/
theorem combine (f g h : T) (c d : ℂ)
    (he : ∀ z : ℂ, 0 < z.re → A f z = c * A g z + d * A h z) (z : ℂ) :
    continued A S b f z = c * continued A S b g z + d * continued A S b h z := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (-z.re)
  induction n generalizing f g h z with
  | zero =>
    have hp : 0 < z.re := by push_cast at hn'; linarith
    simp only [agreement A S b _ z hp, he z hp]
  | succ n ih =>
    by_cases hp : 0 < z.re
    · simp only [agreement A S b _ z hp, he z hp]
    have hm : -(z+1).re < n := by
      rw [Complex.add_re, Complex.one_re]
      push_cast at hn'
      linarith
    rw [step A S b _ _ hp, step A S b g _ hp, step A S b h _ hp,
      ih _ _ _ (transfer A S b ha hb hs f g h c d he) _ hm]
    ring

include ha hb hs in
theorem add (f g h : T) (he : ∀ z : ℂ, 0 < z.re → A f z = A g z + A h z) (z : ℂ) :
    continued A S b f z = continued A S b g z + continued A S b h z := by
  simpa only [one_mul] using combine A S b ha hb hs f g h 1 1 (by simpa only [one_mul]) z

include ha hb hs in
theorem scale (f g : T) (c : ℂ) (he : ∀ z : ℂ, 0 < z.re → A f z = c * A g z) (z : ℂ) :
    continued A S b f z = c * continued A S b g z := by
  simpa only [zero_mul,add_zero] using
    combine A S b ha hb hs f g g c 0 (by simpa only [zero_mul,add_zero]) z
end Cue.CommonDen
