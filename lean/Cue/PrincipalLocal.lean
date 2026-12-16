import Cue.PrincipalPair
import Cue.JetInnerTriple

/-! # Two moving faces and the frozen term at the third
Regular always means that the punctured germ has an analytic extension.
The conclusions concern the specified inner integrals with their
complementary model tails, not the full angular integrals. -/
noncomputable section
namespace Cue.PrincipalLocal
open Filter Set Cone Mellin Endpoint JetInnerWall JetInnerFinal JetInnerFrozen
open PrincipalCharts PrincipalPart ResidueParameter ResidueTerms ResidueNormalized
open scoped Topology Real

variable {k A : ℂ} {L h : ℝ}

theorem origin (hh : 0 < h) (k : ℂ) : amplitude h k 0 = 1 := by
  have hc : WallCut.chord (γ 0) ≤ h := by
    simp [γ,WallCut.chord,PairChart.unit_exp,hh.le]
  simp [amplitude,WallCut.ψ,WallCut.one hh hc]

theorem radial (i : Bool) (hk : k ∈ domain) (ht : k.re < -1/2) :
    ∃ (V : Set ℂ) (z : ℂ), IsOpen V ∧ IsPreconnected V ∧ w₃ k ∈ V ∧ z ∈ V ∧
      0 < z.re ∧ z.re < -2*k.re-1 ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ h : ℝ, 0 < h →
        ∃ F, MeromorphicOn F V ∧ JetInnerMatched.input (amplitude h k) i k L =ᶠ[𝓝 z] F ∧
          Regular (w₃ k) (fun w => contribution k F w -
            ResiduePhysical.model (profiles k A (WallCut.ψ h)) k i w) := by
  obtain ⟨V,z,ho,hc,hw,hz,h₁,h₂,he⟩ := JetInnerTriple.radial i hk.1 ht hk.2
  refine ⟨V,z,ho,hc,hw,hz,h₁,h₂,?_⟩
  filter_upwards [he] with L hL h hh
  obtain ⟨F,hm,hg,hf⟩ := hL (smooth h k) (origin hh k)
  exact ⟨F,hm,hg,(iff_zero (PrincipalPart.sub hf
    (model_part (h := h) (A := A) hk i .radial))).mpr (sub_self _)⟩

theorem triple_frozen (hk : k ∈ domain) (hl : 0 < L) (i : Bool)
    (g : IContCorner.Jets) (h : ℝ) :
    Regular (w₄ k) (contribution k (matched (amplitude h k) L i k g)) := by
  have hx := Connection.mul_residue ((matched_residues (smooth h k) hl hk.2 hk.1 i g).1)
    (JetInnerFinal.regular k (w₄ k))
  exact (iff_zero hx).mpr (mul_zero _)

end Cue.PrincipalLocal
