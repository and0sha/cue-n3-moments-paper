import Cue.AbsoluteLocal

/-! # Absolute residues of the combined local charts

Both integrals converge on Re w > 0. The formula concerns their sum
with multiplicity three for the pair chart, before any angular split
of that sum into separate meromorphic functions. -/
noncomputable section
namespace Cue.AbsoluteJoined
open Filter Mellin Cone ResidueParameter ResidueTerms ResidueOuter WallMaps
open ResiduePhysical ResidueNormalized WallResidual PrincipalCharts Endpoint
open scoped Topology

variable {k : ℂ} {r δ h b : ℝ}

def joined (δ r h : ℝ) (i : Bool) (k w : ℂ) :=
  EdgeMellin.transform i k w - WallResidual.error δ r h i k w

theorem summed (hv : Valid δ r h) (hh : 0 < h) (hk : k ∈ domain) (i : Bool) :
    Meromorphic (joined δ r h i k) ∧
    (∀ w : ℂ, 0 < w.re → MellinConvergent (T r h i k) w ∧
      MellinConvergent (P r h i k) w ∧
      mellin (T r h i k) w + 3 * mellin (P r h i k) w = joined δ r h i k w) ∧
    ∀ f : EdgeFactors.Face, HasResidue (joined δ r h i k) (EdgeFactors.root f k)
      (expected i k (firstExterior k) f) := by
  refine ⟨?_,?_,?_⟩
  · intro w
    have ho := (outer hv.1 hk.1 i (w.re-1)).analytic
      (show w ∈ ResidueWindow.region (w.re-1) from sub_one_lt w.re)
    have he := (ac_meromorphic (smooth_ordinary δ r h i k) w).add ho.meromorphicAt
    exact (EdgeMellin.meromorphic i hk.1 w).sub he
  · intro w hw
    obtain ⟨ht,hp⟩ := chart_mellin i r hh hk.1 hw
    exact ⟨ht.1,hp.1,by rw [ht.2,hp.2,joined,MellinWall.decomposition hv i hk.1 hw,
      add_sub_cancel_right]⟩
  · intro f
    let a := (w₄ k).re-1
    obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk.1 (show a < (w₄ k).re from sub_one_lt _) hk.2
    have hp : EdgeFactors.root f k ∈ ResidueAvoid.window k a := by
      cases f
      · exact p₄
      · exact p₃
      · exact p₂
    have hf : Face k (EdgeFactors.root f k) := by
      cases f <;> simp [Face,EdgeFactors.root]
    have he := (ResidueOuter.assemble (local_error hv.1 hk.1 δ h i a)).residue hk.2 hf hp
    have hs := PrincipalPart.sub (CompleteAbsolute.residues hk i f) he
    rw [sub_zero] at hs
    exact hs

theorem charts (hk : k ∈ domain) (hs : k.re < -1/2) (hb : b < (w₄ k).re) (hh : 0 < h) :
    ∀ i : Bool, Nonempty (Charts (profiles k (firstExterior k) (WallCut.ψ h))
      k i WeylCutoff.χ b) := by
  obtain ⟨δ,_,hv⟩ := valid hh
  obtain ⟨r,hr⟩ := hv.exists
  intro i
  exact WeylCutoff.chart hk hb (AbsoluteLocal.patches hr hk hs i).some

end Cue.AbsoluteJoined
