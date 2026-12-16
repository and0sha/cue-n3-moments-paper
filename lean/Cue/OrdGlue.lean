import Cue.OrdGlueJet
import Cue.SeriesMatchAll

/-! # Matching of the full regular germs from ordinary residues -/
noncomputable section
namespace Cue.OrdGlue
open BasisRoots BasisModes BasisPhysical ResiduePhysical ResidueParameter Frobenius Filter
open scoped Topology

variable {c : Family} {k : ℂ} {l r : Fin 6 → ℂ}

theorem classical (h : Normalized c) (hk : k ∈ domain)
    (hl : Realizes k c true l) (hr : Realizes k c false r) :
    l 0 = r 0 ∧ l 1 = -r 1 ∧ l 2 = r 2 := by
  let e (i : Bool) := pack h (sign i) (if i then l else r)
  have he : ∀ i : Bool, (fun t : ℝ => Physical.original k (1 + sign i*t)) =ᶠ[𝓝[>] 0]
      (e i).physical k := by
    intro i
    cases i
    · exact expand h hr
    · exact expand h hl
  apply OrdGlueJet.identify h
  intro j hj
  simpa only [sign,if_true,Complex.ofReal_neg,Complex.ofReal_one] using
    SeriesMatchAll.jets hk he true hj

theorem same (h : Normalized c) (hk : k ∈ domain)
    (hl : Realizes k c true l) (hr : Realizes k c false r) :
    (fun t => (pack h (sign true) l).F₀ (-t)) = (pack h (sign false) r).F₀ := by
  obtain ⟨a,b,d⟩ := classical h hk hl hr
  rw [OrdGlueJet.inward,OrdGlueJet.outward]
  funext t
  simp [OrdGlueJet.part,OrdGlueJet.flip,a,b,d]

end Cue.OrdGlue
