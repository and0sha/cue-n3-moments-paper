import Cue.EdgeResidue
import Cue.WallMaps

/-!
# Comparing the explicit chart integrals at just three points

The meromorphic function `WallMaps.continued` is determined by the
original integral and the two coordinate models. For each face it is
enough to bound the discrepancy along *some* sequence tending to the
face. The sequences need not be shared by the two signs.
-/
noncomputable section
namespace Cue.EdgeCharts
open Endpoint Connection Cone Mellin ResidueNormalized ResidueParameter
open ResidueTerms ResiduePhysical Filter WallResidual WallMaps EdgeResidue
open scoped Topology

variable {k A p u v : ℂ} {δ r h b : ℝ} {i : Bool} {F G : ℂ → ℂ}

/-- Boundedness along a sequence in a punctured neighborhood. -/
def Test (p : ℂ) (F : ℂ → ℂ) :=
  ∃ C : ℝ, ∃ᶠ w in 𝓝[≠] p, ‖F w‖ ≤ C

theorem test_of_local (hp : p ∈ ResidueAvoid.window k b) (hk : k ∈ domain)
    (hf : Face k p) (hl : ResidueOuter.Local k p F) : Test p F := by
  obtain ⟨T,ht,he⟩ := hl.expression hp
  have hc := (ht.regular hk.2 hf).continuousAt.norm
  refine ⟨‖T p‖+1,Eventually.frequently ?_⟩
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds
    (hc.eventually (gt_mem_nhds (lt_add_one ‖T p‖)))] with w hw h'
  rw [← hw]
  exact le_of_lt h'

theorem equal (hf : HasResidue F p u) (hg : HasResidue G p v)
    (ht : Test p (fun w => F w - G w)) : u = v := by
  obtain ⟨C,hc⟩ := ht
  obtain ⟨f,hf,rfl,he⟩ := hf
  obtain ⟨g,hg,rfl,he'⟩ := hg
  by_contra hn
  have hh : ∀ᶠ w in 𝓝 p, ‖w-p‖ * C < ‖f w-g w‖ :=
    (continuousAt_id.sub (continuousAt_const (y := p))).norm.mul_const C
      |>.eventually_lt (hf.continuousAt.sub hg.continuousAt).norm (by
        simpa using norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  obtain ⟨w,hw,hw',hw'',h'⟩ := (hc.and_eventually
    (he.and (he'.and (mem_nhdsWithin_of_mem_nhds hh)))).exists
  rw [hw',hw'',← mul_sub,norm_mul] at h'
  exact h'.not_ge (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

def AtFaces (δ r h : ℝ) (k A : ℂ) :=
  ∀ i : Bool, ∀ p, Face k p → Test p (continued δ r h i k A)

theorem all_to_three (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (hc : WallMaps.Class δ r h k A b) : AtFaces δ r h k A := by
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk.1 hb hk.2
  intro i p hp
  have hw : p ∈ ResidueAvoid.window k b := by
    rcases hp with rfl|rfl|rfl
    · exact p₂
    · exact p₃
    · exact p₄
  exact test_of_local hw hk hp (hc i p hw)

theorem compare (hr : 0 < r) (hk : k ∈ domain) (hf : Face k p)
    (ht : Test p (continued δ r h i k A))
    (h₁ : HasResidue (EdgeMellin.transform i k) p u)
    (h₂ : HasResidue (model (profiles k A (WallCut.ψ h)) k i) p v) : u = v := by
  let a := (w₄ k).re-1
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk.1 (show a < (w₄ k).re by unfold a;linarith) hk.2
  have hp : p ∈ ResidueAvoid.window k a := by
    rcases hf with rfl|rfl|rfl
    · exact p₂
    · exact p₃
    · exact p₄
  have he := (ResidueOuter.assemble (local_error hr hk.1 δ h i a)).residue hk.2 hf hp
  rw [← add_zero v]
  refine equal h₁ (h₂.add he) ?_
  unfold continued at ht
  simpa only [sub_sub,add_comm] using ht

theorem identify (hr : 0 < r) (hk : k ∈ domain) (ht : AtFaces δ r h k A) (i : Bool) :
    amplitude i .triple k = A ∧ amplitude i .radial k = radialValue i k ∧
      amplitude i .pair k = pairValue i k := by
  have hj (p : ℂ) (hp : Face k p) : AnalyticAt ℂ (fun w => Models.J i w k) p := by
    cases i
    · exact (Faces.regular hk.2 p hp).1
    · exact (Faces.regular hk.2 p hp).2
  obtain ⟨h₄,h₃,h₂⟩ := (Strip.scaled k (profiles k A (WallCut.ψ h))).model_residues hk.2
    (show Profiles.Regular k (fun w => Models.J i w k) from
      ⟨hj _ (.inr (.inr rfl)),hj _ (.inr (.inl rfl)),hj _ (.inl rfl)⟩)
  refine ⟨compare hr hk (.inr (.inr rfl)) (ht i _ (.inr (.inr rfl)))
    (residue i .triple hk) h₄,?_,?_⟩
  · rw [radialValue,← Models.radial_eq]
    convert compare hr hk (.inr (.inl rfl)) (ht i _ (.inr (.inl rfl)))
      (residue i .radial hk) h₃ using 1
    simp only [Strip.scaled,profiles,Models.radial,Models.continued]
    ring
  · rw [pairValue,← Models.pair_eq i hk.1 (WallCut.smooth_ψ h).continuous (WallCut.even h)]
    convert compare hr hk (.inl rfl) (ht i _ (.inl rfl)) (residue i .pair hk) h₂ using 1
    simp only [Strip.scaled,profiles,Models.pair,Models.continued]
    ring

end Cue.EdgeCharts
