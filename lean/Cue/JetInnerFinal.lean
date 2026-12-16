import Cue.JetInnerWall

/-! The pair coefficient from the inner moving kernel, the matched
exterior model and the regular pair-face integral. -/
noncomputable section
namespace Cue.JetInnerFinal

open JetInnerWall JetInnerMatched Filter Set Cone Mellin Endpoint
open scoped Topology

def contribution (k : ℂ) (F : ℂ → ℂ) (w : ℂ) := (4:ℂ)^w * D k * F w

theorem regular (k w : ℂ) : AnalyticAt ℂ (fun z : ℂ => (4:ℂ)^z * D k) w :=
  (show Differentiable ℂ (fun z : ℂ => (4:ℂ)^z * D k) from
    (show Differentiable ℂ (fun z : ℂ => (4:ℂ)^z) from fun _ =>
      DifferentiableAt.const_cpow (by fun_prop) (.inl (by norm_num))).mul_const _).analyticAt _

theorem pair (i : Bool) {k : ℂ} (hk : -1 < k.re) (hn : Nonresonant k) (ht : k.re < -1/2) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ w₂ k ∈ V ∧
      (∃ z ∈ V, 0 < z.re ∧ z.re < -2*k.re-1) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
        (∃ F, Valid (amplitude h k) i k L V F) ∧
        ∀ F, Valid (amplitude h k) i k L V F →
          HasResidue (contribution k F) (w₂ k)
            (pairFactor k * Models.J i (w₂ k) k - outside h k i) := by
  obtain ⟨V,ho,hc,hw,hz,he⟩ := JetInnerMatched.unique i hk hn ht
  refine ⟨V,ho,hc,hw,hz,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with L hL hl
  filter_upwards [cutoff (L := L) hl] with h hh
  obtain ⟨ha,hr⟩ := hL (smooth h k)
  refine ⟨ha,?_⟩
  intro F hF
  rw [← normalize i hk hh,add_sub_cancel_right]
  exact Connection.mul_residue (hr F hF) (regular k (w₂ k))

end Cue.JetInnerFinal
