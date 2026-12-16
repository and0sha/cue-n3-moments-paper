import Cue.EdgeRatios

/-!
# Recovering one-sided asymptotic coefficients

Any finite Frobenius approximation at a single fixed parameter has
the actual Mellin amplitudes as its three leading coefficients. No
assumption on how the approximation depends on k is needed.
-/
noncomputable section
namespace Cue.EdgeProjection
open Complex Filter Cone Connection Mellin ResidueParameter ResidueWindow
open ResiduePhysical EdgeResidue Frobenius Asymptotics
open scoped Topology Real

variable {k z : ℂ} {i : Bool} {b c : ℝ} {e L R : Expansion}

def Approx (i : Bool) (k : ℂ) (e : Expansion) (b : ℝ) : Prop :=
  (fun t => Physical.original k (1 + sign i * t) - e.physical k t) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))

theorem coefficients (hk : k ∈ domain) (hb : b < (w₄ k).re) (h : Approx i k e b) :
    e.F₄ 0 = amplitude i .triple k ∧ e.F₃ 0 = amplitude i .radial k ∧
      e.F₂ 0 = amplitude i .pair k := by
  have hf : finite b (physical i WeylCutoff.χ k) k e := by
    apply WeylCutoff.finite hk.1
    refine IsBigO.congr' h ?_ (EventuallyEq.refl _ _)
    filter_upwards [WeylCutoff.near.filter_mono nhdsWithin_le_nhds] with t ht
    simp [physical,Strip.physical,ht]
  obtain ⟨hb',p₄,p₃,p₂⟩ := faces_mem hk.1 hb
  have he : transform e (physical i WeylCutoff.χ k) k =ᶠ[𝓝 1] EdgeMellin.transform i k := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    exact (original hf hk.1 hb hw).2.symm.trans (actual i hk.1 hw).2
  have hs {p : ℂ} (hp : p ∈ region b) := continue_on (connected_region b) (meromorphic hf)
    (EdgeMellin.meromorphic i hk.1).meromorphicOn (show 1 ∈ region b from hb'.trans (by norm_num)) he hp
  obtain ⟨a₄,a₃,a₂⟩ := residues hf hk.1 hb hk.2
  exact ⟨(congr_residue a₄ (hs p₄)).unique (residue i .triple hk),
    (congr_residue a₃ (hs p₃)).unique (residue i .radial hk),
    (congr_residue a₂ (hs p₂)).unique (residue i .pair hk)⟩

theorem ratios (h : EdgeRatios.Samples z) (hk : k ∈ domain)
    (hb : b < (w₄ k).re) (hc : c < (w₄ k).re)
    (hl : Approx true k L b) (hr : Approx false k R c) :
    L.F₄ 0 = R.F₄ 0 ∧ (R.F₄ 0 ≠ 0 → L.F₄ 0 / R.F₄ 0 = 1) ∧
    R.F₃ 0 ≠ 0 ∧ R.F₂ 0 ≠ 0 ∧ L.F₃ 0 / R.F₃ 0 = 2 * cos (π*k) ∧
    L.F₂ 0 / R.F₂ 0 = -cot (π*k) := by
  obtain ⟨a,b,c⟩ := coefficients hk hb hl
  obtain ⟨d,e,f⟩ := coefficients hk hc hr
  rw [a,b,c,d,e,f]
  obtain ⟨h₄,hs⟩ := EdgeRatios.scaled_ratios h hk
  exact ⟨h₄,fun hn => by rw [h₄,div_self hn],hs⟩

end Cue.EdgeProjection
