import Cue.ExteriorSeries

/-! # The absolute normalization theorem on the entire nonresonant set

There is no lower bound on Re k. The moment is the actual exterior
Weyl integral. The three constants are exactly those in (4.3), (4.4)
and the beta product following (4.5). -/
noncomputable section
namespace Cue.ExteriorFinal
open Cone Filter Set EdgeFactors Endpoint WeylCutoff ResiduePhysical
open ExteriorGerm ExteriorMellin ExteriorIdentification ExteriorSeries
open CompleteAbsolute Mellin AbsoluteSecond OrdGlueSeries OrdGlueBounds
open StepExpansion
open scoped Topology

variable {k : ℂ}

theorem unique (hk : Nonresonant k) {e : Frobenius.Expansion} (he : Matches k e) :
    e.F₄ 0 = firstExterior k ∧ e.F₃ 0 = secondExterior k ∧ e.F₂ 0 = thirdExterior k :=
  ⟨coefficient_eq hk he .triple,coefficient_eq hk he .radial,coefficient_eq hk he .pair⟩

theorem mellin (hk : Nonresonant k) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ w : ℂ, edge k < w.re → HasMellin (physical false χ k) w (F w)) ∧
      HasResidue F (w₄ k) (firstExterior k) ∧
      HasResidue F (w₃ k) (secondExterior k) ∧
      HasResidue F (w₂ k) (thirdExterior k) := by
  obtain ⟨_,_,_,_,he⟩ := realize hk
  exact ⟨_,ExteriorMellin.meromorphic he,fun _ hw => ExteriorMellin.right he hw,
    identified hk he .triple,identified hk he .radial,identified hk he .pair⟩

def Statement (k : ℂ) : Prop :=
  ∃ (f g₄ g₃ g₂ : Seq) (C R : ℝ), 0 ≤ C ∧ 1 ≤ R ∧
    g₄ 0 = 1 ∧ g₃ 0 = 1 ∧ g₂ 0 = 1 ∧
    Control C R f ∧ Control C R g₄ ∧ Control C R g₃ ∧ Control C R g₂ ∧
    ∀ t : ℝ, 0 < t → t ≤ 1/(2*R) →
      Physical.original k (1+t) =
        combine k t (series f t) (series g₄ t) (series g₃ t) (series g₂ t) ∧
      ∀ N : ℕ, ‖Physical.original k (1+t) -
        combine k t (trunc f N t) (trunc g₄ N t) (trunc g₃ N t) (trunc g₂ N t)‖ ≤
          2*C*(R*t)^N * weight k t

theorem expansion (hk : Nonresonant k) : Statement k := by
  obtain ⟨c,h,v,_,hv⟩ := realize hk
  let P (t : ℝ) := 0 < t → Physical.original k (1+t) =
    combine k t (OrdGlueJet.part c v t) (c 3 t) (c 4 t) (c 5 t)
  have hp : ∀ᶠ x in 𝓝 0, P x := eventually_nhdsWithin_iff.mp (formula hk h hv)
  obtain ⟨a,D,R,he,hm⟩ := common h P hp
  let C := max D (D*‖v 0‖ + D*‖v 1‖ + D*‖v 2‖)
  have hC : 0 ≤ C := he.nonneg.trans (le_max_left _ _)
  have hg (j : Fin 6) : Good C R (a j) :=
    (base he j).bound.mono he.radius (le_max_left _ _)
  have hr := OrdGlueSeries.regular he v
  have hf : Good C R (OrdGlueSeries.ordinary a v) :=
    hr.bound.mono he.radius (le_max_right _ _)
  refine ⟨_,_,_,_,C,R,hC,he.radius,he.initial 3,he.initial 4,he.initial 5,
    control hC he.radius hf,control hC he.radius (hg 3),control hC he.radius (hg 4),
    control hC he.radius (hg 5),?_⟩
  intro t ht hu
  have hs : |t| ≤ 1/(2*R) := by rwa [abs_of_pos ht]
  have hx := hm t hs ht
  rw [hr.eq hs,he.value _ hs 3,he.value _ hs 4,he.value _ hs 5] at hx
  simp only [real_value] at hx
  refine ⟨hx,?_⟩
  intro N
  rw [hx]
  exact error hC he.radius hf (hg 3) (hg 4) (hg 5) k ht hu N

theorem absolute (h₄ : ∀ m : ℤ, 4*k ≠ m) (h₃ : ∀ m : ℤ, 3*k ≠ m) :
    Statement k ∧ firstExterior k ≠ 0 ∧ secondExterior k ≠ 0 ∧ thirdExterior k ≠ 0 := by
  have hk : Nonresonant k := ⟨h₄,h₃⟩
  exact ⟨expansion hk,CompleteAbsolute.nonzero hk .triple,CompleteAbsolute.nonzero hk .radial,
    CompleteAbsolute.nonzero hk .pair⟩

end Cue.ExteriorFinal
