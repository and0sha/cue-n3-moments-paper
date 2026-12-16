import Cue.FirstTransfer
import Cue.FirstAbel

/-! # Unconditional nontriviality of the first exterior Mellin residue

The cleared numerator at k = −5 is computed by an Abelian limit.
On the strip −6 < Re k < 0 the exponent after 27 shifts is large
enough to use the same analytic numerator throughout. -/
noncomputable section
namespace Cue.FirstNonzero
open FirstTransfer EdgeResidue EdgeFactors ResidueParameter Cone
open Filter Set ResiduePhysical WeylCutoff
open scoped Topology

theorem normalization (n : ℕ) (hn : 5 ≤ n) :
    numerator false n (-5) 11 =
    tailProd .triple n (-5) 11 * FirstAsymptotic.amplitude (-5) := by
  let v (y : ℝ) := 11+(y:ℂ)
  have ht : Tendsto v (𝓝[>] 0) (𝓝 11) := by
    simpa [v] using ((show Continuous v by unfold v;fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hm := (FirstJoint.numerator_w n 11
    (by norm_num;linarith [show (5:ℝ) ≤ n by exact_mod_cast hn])).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique hm
  refine ((((diff_w .triple n (-5)).continuous.tendsto 11).comp ht).mul FirstAbel.abel).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hw : 11 < (v y).re := by simpa [v] using (show 0 < y from hy)
  simp only [Function.comp_apply,← at_pole hw n hn,v]
  ring

theorem normalized (n : ℕ) (hn : 5 ≤ n) :
    numerator false n (-5) 11 ≠ 0 := by
  rw [normalization n hn]
  apply mul_ne_zero (FirstTransfer.nonzero n)
  have h := FirstAsymptotic.positive (b := -5) (by norm_num)
  rw [Complex.ofReal_neg,Complex.ofReal_ofNat] at h
  intro he
  simp [he] at h

def cleared (z : ℂ) := numerator false 26 z (w₄ z)

theorem analytic : AnalyticOnNhd ℂ cleared strip := by
  intro z hz
  apply num_k (diff_root .triple) hz
  have hh : z.re < 0 := hz.2
  norm_num [root,w₄]
  linarith

theorem exists_ne : ∃ z ∈ domain, amplitude false .triple z ≠ 0 := by
  by_contra! h
  let a : ℂ := -1/2 + Complex.I
  have ha : a ∈ strip := by norm_num [strip,a]
  have he : cleared =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -1 < a.re by norm_num [a]),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show a.re < 0 by norm_num [a]),
      Complex.continuous_im.continuousAt.eventually_ne (show a.im ≠ 0 by norm_num [a])] with z hl hu hi
    have hz : z ∈ domain := ⟨hl,off_axis hi⟩
    have hd := EdgeFactors.nonzero .triple 26 hz
    have hm := h z hz
    have hn : 0 < (root .triple z).re + ((26:ℕ):ℝ) := by
      have : z.re < 0 := hu
      norm_num [root,w₄];linarith
    rw [amp_eq false hl hn hd,answer,div_eq_zero_iff] at hm
    exact hm.resolve_right hd
  have h₀ := analytic.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    FirstTransfer.connected ha he (show (-5:ℂ) ∈ strip by norm_num [strip])
  rw [cleared,show w₄ (-5) = 11 by norm_num [w₄]] at h₀
  exact normalized 26 (by decide) h₀

theorem germ {k : ℂ} (hk : k ∈ domain) :
    ∀ᶠ z in 𝓝[≠] k, amplitude false .triple z ≠ 0 := by
  obtain ⟨y,hy,he⟩ := exists_ne
  have ha := varies false .triple
  refine (ha k hk).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hh
  have hzero : amplitude false .triple =ᶠ[𝓝 k] (fun _ => 0) :=
    (ha k hk).frequently_zero_iff_eventually_zero.mp hh.frequently
  exact he (ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    ResidueParameter.connected hk hzero hy)

end Cue.FirstNonzero
