import Cue.PositivePole
import Cue.SeriesLower
import Cue.OrdGrowth

/-! # All three exterior coefficients are nonzero as analytic germs -/
noncomputable section
namespace Cue.PositiveGerm
open FirstTransfer EdgeResidue EdgeFactors ResidueParameter Cone
open Filter Set ResiduePhysical WeylCutoff
open scoped Topology

def cleared (f : Face) (z : ℂ) := numerator false 26 z (root f z)

theorem analytic (f : Face) : AnalyticOnNhd ℂ (cleared f) strip := by
  intro z hz
  apply num_k (diff_root f) hz
  have hh : z.re < 0 := hz.2
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith

theorem transfer (f : Face) {b : ℂ} (hb : b ∈ strip) (hne : cleared f b ≠ 0) : ∃ z ∈ domain, amplitude false f z ≠ 0 := by
  by_contra! h
  let a : ℂ := -1/2 + Complex.I
  have ha : a ∈ strip := by norm_num [strip,a]
  have he : cleared f =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -1 < a.re by norm_num [a]),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show a.re < 0 by norm_num [a]),
      Complex.continuous_im.continuousAt.eventually_ne (show a.im ≠ 0 by norm_num [a])] with z hl hu hi
    have hz : z ∈ domain := ⟨hl,off_axis hi⟩
    have hd := EdgeFactors.nonzero f 26 hz
    have hm := h z hz
    have hn : 0 < (root f z).re + ((26:ℕ):ℝ) := by
      have : z.re < 0 := hu
      cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith
    rw [amp_eq false hl hn hd,answer,div_eq_zero_iff] at hm
    exact hm.resolve_right hd
  exact hne ((analytic f).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    FirstTransfer.connected ha he hb)

theorem exists_ne (f : Face) : ∃ z ∈ domain, amplitude false f z ≠ 0 := by
  cases f
  · exact FirstNonzero.exists_ne
  · exact transfer .radial (b := -3) (by norm_num [strip])
      (PositivePole.radial (by simpa [PositiveDiverge.Growth] using OrdGrowth.lower))
  · exact transfer .pair (b := -3/2) (by norm_num [strip])
      (PositivePole.pair (by simpa [PositiveDiverge.Growth] using SeriesLower.pair))

theorem germ (f : Face) {k : ℂ} (hk : k ∈ domain) :
    ∀ᶠ z in 𝓝[≠] k, amplitude false f z ≠ 0 := by
  obtain ⟨y,hy,he⟩ := exists_ne f
  have ha := varies false f
  refine (ha k hk).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hh
  have hzero : amplitude false f =ᶠ[𝓝 k] (fun _ => 0) :=
    (ha k hk).frequently_zero_iff_eventually_zero.mp hh.frequently
  exact he (ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    ResidueParameter.connected hk hzero hy)

end Cue.PositiveGerm
