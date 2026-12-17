import Cue.ExteriorSimple

/-! # Opposite residues in k when two leading exponents meet -/
noncomputable section
namespace Cue.ExteriorCancellation
open Filter Endpoint PrincipalPart AbsoluteForm AbsoluteValues EdgeFactors CompleteAbsolute
open scoped Topology

attribute [local fun_prop] AbsoluteForm.entire

theorem simple {p d : ℂ} {f : Face} {F : ℂ → ℂ}
    (ha : Differentiable ℂ F) (hn : F p ≠ 0) (he : P f p = d * F p)
    (hq : ∀ z, Q f z = (z-p)*F z) : HasResidue (exterior f) p d := by
  refine ⟨fun z => P f z / F z, ((analyticP f).analyticAt p).div (ha.analyticAt p) hn,
    (div_eq_iff hn).mpr he,?_⟩
  filter_upwards [ExteriorContinuation.germs f p,self_mem_nhdsWithin] with z hz hp
  have h := sub_ne_zero.mpr (show z ≠ p from hp)
  rw [← hz,B,hq,← div_div,← mul_div_assoc,mul_div_cancel₀ _ h]

theorem four :
    HasResidue (exterior .triple) (-4) (-b) ∧
    HasResidue (exterior .radial) (-4) b := by
  constructor
  · apply simple (F := fun z => -F₄ z) (by unfold F₄;fun_prop)
      (neg_ne_zero.mpr nz_four.1) (by simpa using at_four₄)
    intro z
    simp only [Q,F₄]
    rw [AbsoluteForm.next (-z-4),show (-z-4:ℂ)+1 = -z-3 by ring]
    ring
  · apply simple (F := F₃) (by unfold F₃;fun_prop) nz_four.2 at_four₃
    intro z
    simp only [Q,F₃]
    rw [AbsoluteForm.next (z+4),show (z+4:ℂ)+1 = z+5 by ring]
    ring

theorem halves :
    HasResidue (exterior .radial) (-5/2) (-c) ∧
    HasResidue (exterior .pair) (-5/2) c := by
  constructor
  · apply simple (F := fun z => -G₃ z) (by unfold G₃;fun_prop)
      (neg_ne_zero.mpr nz_half.1) (by simpa using at_half₃)
    intro z
    simp only [Q,G₃]
    rw [AbsoluteForm.next (-z-5/2),show (-z-5/2:ℂ)+1 = -z-3/2 by ring]
    ring
  · apply simple (F := G₂) (by unfold G₂;fun_prop) nz_half.2 at_half₂
    intro z
    simp only [Q,G₂]
    rw [AbsoluteForm.next (z+5/2),show (z+5/2:ℂ)+1 = z+7/2 by ring]
    ring

theorem cancel :
    Regular (-4) (fun z => exterior .triple z + exterior .radial z) ∧
    Regular (-5/2) (fun z => exterior .radial z + exterior .pair z) :=
  ⟨(iff_zero (four.1.add four.2)).mpr (neg_add_cancel _),
    (iff_zero (halves.1.add halves.2)).mpr (neg_add_cancel _)⟩

end Cue.ExteriorCancellation
