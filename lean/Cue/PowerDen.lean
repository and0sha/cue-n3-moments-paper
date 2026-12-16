import Cue.CommonDen

/-!
# One regularizing power for every test

Pass from the common finite-product denominator to a common power of the
local parameter. The power may exceed the actual pole order. All linear
relations holding in the original half-plane survive the regularization.
-/

noncomputable section
namespace Cue.PowerDen

open Filter Glue CommonDen
open scoped Topology

variable {T : Type}

private theorem linear {U M : T → ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hu : Laurent.Regularizes a m M U)
    (ho : ∀ f w, w ≠ a → U f w = (w-a)^m * M f w)
    (f g h : T) (c d : ℂ) (he : ∀ w : ℂ, M f w = c * M g w + d * M h w)
    (z : ℂ) : U f z = c * U g z + d * U h z := by
  have hh (w : ℂ) (hw : w ≠ a) : U f w = c * U g w + d * U h w := by
    rw [ho f _ hw, ho g _ hw, ho h _ hw, he]
    ring
  by_cases h₀ : z = a
  · subst z
    have hp : AnalyticAt ℂ (fun w => c * U g w + d * U h w) a :=
      (analyticAt_const.mul (hu.analytic g)).add (analyticAt_const.mul (hu.analytic h))
    apply ((hu.analytic f).frequently_eq_iff_eventually_eq hp).mp _ |>.self_of_nhds
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hh w hw
  exact hh z h₀

theorem regularize (A : T → ℂ → ℂ) (S : T → T) (b : ℂ → ℂ)
    (ha : ∀ f z, 0 < z.re → AnalyticAt ℂ (A f) z)
    (hb : Differentiable ℂ b) (hn : b 5 ≠ 0)
    (hs : ∀ f z, 3 < z.re → b (z+1) * A f z = A (S f) (z+1))
    (a : ℂ) :
    ∃ (m : ℕ) (U : T → ℂ → ℂ), Laurent.Regularizes a m (continued A S b) U ∧
      (∀ f g h : T, (∀ z : ℂ, 0 < z.re → A f z = A g z + A h z) →
        ∀ w : ℂ, U f w = U g w + U h w) ∧
      (∀ (f g : T) (c : ℂ), (∀ z : ℂ, 0 < z.re → A f z = c * A g z) →
        ∀ w : ℂ, U f w = c * U g w) := by
  obtain ⟨n,hpos,hd,hp,hnum,_⟩ := common A S b ha hb hn hs a
  have hne : ¬ ∀ᶠ w in 𝓝 a, denom b n w = 0 := by
    intro hv
    obtain ⟨w,hw,hw'⟩ := (hp.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact hw.1 hw'
  obtain ⟨m,g,hg,hg₀,he⟩ :=
    (hd.analyticAt a).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  let U := fun (f : T) (w : ℂ) =>
    if w = a then A (S^[n] f) (w+n) / g w else (w-a)^m * continued A S b f w
  have ho (f : T) (w : ℂ) (hw : w ≠ a) : U f w = (w-a)^m * continued A S b f w :=
    if_neg hw
  have hu : Laurent.Regularizes a m (continued A S b) U := by
    constructor
    · intro f
      apply ((hnum _ hpos f).div hg hg₀).congr
      have hh := eventually_nhdsWithin_iff.mp hp
      filter_upwards [he, hh, hg.continuousAt.eventually_ne hg₀] with w hw hw' hwg
      by_cases h : w = a
      · exact (if_pos h).symm
      change A (S^[n] f) (w+n) / g w = _
      rw [ho f w h, div_eq_iff hwg, ← (hw' h).2 f, hw, smul_eq_mul]
      ring
    · intro f
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ho f w hw
  refine ⟨m,U,hu,?_,?_⟩
  · intro f g h hv w
    simpa only [one_mul] using linear hu ho f g h 1 1
      (by simpa only [one_mul] using CommonDen.add A S b ha hb hs f g h hv) w
  · intro f g c hv w
    simpa only [zero_mul,add_zero] using linear hu ho f g g c 0
      (by simpa only [zero_mul,add_zero] using CommonDen.scale A S b ha hb hs f g c hv) w
end Cue.PowerDen
