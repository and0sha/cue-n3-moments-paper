import Cue.CompleteAbsolute

/-! # Vanishing of all three principal parts of the sum of chart discrepancies -/
noncomputable section
namespace Cue.AbsoluteCharts
open Filter Mellin Cone ResidueParameter ResidueTerms ResidueOuter WallMaps
open PrincipalCharts PrincipalPart EdgeCharts
open scoped Topology

variable {k p : ℂ} {r δ h : ℝ}

theorem all (hr : 0 < r) (hk : k ∈ domain) :
    AtFaces δ r h k (firstExterior k) :=
  (every hr hk).mpr (CompleteAbsolute.physical hk)

theorem regular (hr : 0 < r) (hk : k ∈ domain) (i : Bool) (f : EdgeFactors.Face) :
    Regular (EdgeFactors.root f k) (continued δ r h i k (firstExterior k)) := by
  apply (iff_zero (part hr hk i f)).mpr
  exact sub_eq_zero.mpr (CompleteAbsolute.physical hk i f)

theorem at_face (hr : 0 < r) (hk : k ∈ domain) (i : Bool) (hp : Face k p) :
    Local k p (continued δ r h i k (firstExterior k)) := by
  obtain ⟨f,rfl⟩ : ∃ f : EdgeFactors.Face, p = EdgeFactors.root f k := by
    rcases hp with rfl|rfl|rfl
    · exact ⟨.pair,rfl⟩
    · exact ⟨.radial,rfl⟩
    · exact ⟨.triple,rfl⟩
  obtain ⟨G,ha,he⟩ := regular (δ := δ) (h := h) hr hk i f
  exact .congr (.term (.hol ha)) he.symm

theorem sub {F G : ℂ → ℂ} (hf : Local k p F) (hg : Local k p G) :
    Local k p (fun w => F w - G w) := by
  have h : Local k p (fun _ => (-1:ℂ)) := .term (.hol analyticAt_const)
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (h.mul hg)

/-- A permitted translated pole accounts for an arbitrary finite
principal part at its center. The radial denominator has slope two. -/
theorem shifted {D F : ℂ → ℂ} {a : ℂ} (hd : Den k D) (ha : a ≠ 0)
    (he : ∀ z, D z = a*(z-p)) (hf : MeromorphicAt F p) : Local k p F := by
  obtain ⟨n,hn⟩ := hf
  have hpow (j : ℕ) : Piece k p (fun w => ((w-p)⁻¹)^j) := by
    induction j with
    | zero => simp only [pow_zero];exact .hol analyticAt_const
    | succ j ih =>
      have h : Piece k p (fun w => (w-p)⁻¹) := by
        have h' : Piece k p (fun w => a*(D w)⁻¹) := .mul (.hol analyticAt_const) (.pole hd)
        simpa only [he,mul_inv,← mul_assoc,mul_inv_cancel₀ ha,one_mul] using h'
      simp only [pow_succ]
      exact ih.mul h
  refine .congr (.term ((hpow n).mul (.hol hn))) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn' := pow_ne_zero n (sub_ne_zero.mpr (show w ≠ p from hw))
  rw [smul_eq_mul,inv_pow,inv_mul_cancel_left₀ hn']

end Cue.AbsoluteCharts
