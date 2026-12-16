import Cue.PrincipalPart

/-! # The complete principal part of the chart discrepancy
At the three moving points the entire dependence on the auxiliary
cutoffs drops out. In particular all Taylor and remote terms cancel. -/
noncomputable section
namespace Cue.PrincipalCharts
open Endpoint Connection Cone Mellin ResidueNormalized ResidueParameter
open ResidueTerms ResiduePhysical Filter WallResidual WallMaps EdgeResidue
open PrincipalPart EdgeCharts
open scoped Topology

variable {k A : ℂ} {δ r h : ℝ} {i : Bool} {f : EdgeFactors.Face}

def expected (i : Bool) (k A : ℂ) : EdgeFactors.Face → ℂ
  | .triple => A
  | .radial => radialValue i k
  | .pair => pairValue i k

def defect (i : Bool) (k A : ℂ) (f : EdgeFactors.Face) :=
  amplitude i f k - expected i k A f

theorem model_part (hk : k ∈ domain) (i : Bool) (f : EdgeFactors.Face) :
    HasResidue (model (profiles k A (WallCut.ψ h)) k i)
      (EdgeFactors.root f k) (expected i k A f) := by
  have hj (p : ℂ) (hp : Face k p) : AnalyticAt ℂ (fun w => Models.J i w k) p := by
    cases i
    · exact (Faces.regular hk.2 p hp).1
    · exact (Faces.regular hk.2 p hp).2
  obtain ⟨h₄,h₃,h₂⟩ := (Strip.scaled k (profiles k A (WallCut.ψ h))).model_residues hk.2
    (show Profiles.Regular k (fun w => Models.J i w k) from
      ⟨hj _ (.inr (.inr rfl)),hj _ (.inr (.inl rfl)),hj _ (.inl rfl)⟩)
  cases f
  · exact h₄
  · rw [expected,radialValue,← Models.radial_eq]
    convert h₃ using 1
    simp only [Strip.scaled,profiles,Models.radial,Models.continued]
    ring
  · rw [expected,pairValue,← Models.pair_eq i hk.1 (WallCut.smooth_ψ h).continuous (WallCut.even h)]
    convert h₂ using 1
    simp only [Strip.scaled,profiles,Models.pair,Models.continued]
    ring

theorem part (hr : 0 < r) (hk : k ∈ domain) (i : Bool) (f : EdgeFactors.Face) :
    HasResidue (continued δ r h i k A) (EdgeFactors.root f k) (defect i k A f) := by
  let b := (w₄ k).re - 1
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk.1 (show b < (w₄ k).re from sub_one_lt _) hk.2
  have hp : EdgeFactors.root f k ∈ ResidueAvoid.window k b := by
    cases f
    · exact p₄
    · exact p₃
    · exact p₂
  have hf : Face k (EdgeFactors.root f k) := by
    cases f <;> simp [Face,EdgeFactors.root]
  have he := (ResidueOuter.assemble (local_error hr hk.1 δ h i b)).residue hk.2 hf hp
  have hv := PrincipalPart.sub (residue i f hk) he
  rw [sub_zero] at hv
  exact PrincipalPart.sub hv (model_part hk i f)

theorem regularized (hr : 0 < r) (hk : k ∈ domain) (i : Bool) (f : EdgeFactors.Face) :
    Regular (EdgeFactors.root f k) (fun w => continued δ r h i k A w -
      defect i k A f / (w - EdgeFactors.root f k)) :=
  PrincipalPart.split (part hr hk i f)

theorem iff_cancel (hr : 0 < r) (hk : k ∈ domain) :
    Test (EdgeFactors.root f k) (continued δ r h i k A) ↔
      amplitude i f k = expected i k A f := by
  have hf := part (δ := δ) (h := h) (A := A) hr hk i f
  exact ⟨fun ht => sub_eq_zero.mp (zero hf ht),
    fun he => test ((iff_zero hf).mpr (sub_eq_zero.mpr he))⟩

theorem every (hr : 0 < r) (hk : k ∈ domain) :
    AtFaces δ r h k A ↔ ∀ i f, amplitude i f k = expected i k A f := by
  constructor
  · intro ht i f
    exact (iff_cancel (δ := δ) (h := h) hr hk).mp
      (ht i _ (by cases f <;> simp [Face,EdgeFactors.root]))
  · intro he i p hp
    rcases hp with rfl|rfl|rfl
    · exact (iff_cancel hr hk).mpr (he i .pair)
    · exact (iff_cancel hr hk).mpr (he i .radial)
    · exact (iff_cancel hr hk).mpr (he i .triple)

theorem independent {δ' r' h' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hk : k ∈ domain)
    (i : Bool) (f : EdgeFactors.Face) : Regular (EdgeFactors.root f k)
      (fun w => continued δ r h i k A w - continued δ' r' h' i k A w) :=
  (iff_zero (PrincipalPart.sub (part hr hk i f) (part hr' hk i f))).mpr (sub_self _)

end Cue.PrincipalCharts
