import Cue.ExteriorGerm

/-! # The Mellin continuation of the cut-off exterior Weyl integral -/
noncomputable section
namespace Cue.ExteriorMellin
open Complex Filter Set MeasureTheory Cone Frobenius WeylCutoff ResiduePhysical
open ExteriorGerm ResidueWindow Endpoint EdgeFactors ExteriorStrip
open scoped Topology

variable {k w : ℂ} {e : Expansion}

/-- The rightmost of the four leading abscissas. -/
def edge (k : ℂ) := max (max 0 (w₄ k).re) (max (w₃ k).re (w₂ k).re)

theorem high (k : ℂ) : edge k < -(4*lower k+9)+1 := by
  obtain ⟨hb,_,h⟩ := contains k
  have hl : lower k < k.re := h.1
  norm_num [edge,w₄,w₃,w₂,max_lt_iff]
  constructor <;> constructor <;> linarith

def continued (k : ℂ) (e : Expansion) := transform e (physical false χ k) k

theorem meromorphic (h : Matches k e) : Meromorphic (continued k e) := fun w =>
  ResidueWindow.meromorphic (exact_tail h (w.re-1)) w (sub_one_lt w.re)

theorem add {f g : ℝ → ℂ} {b c : ℂ} (h : HasMellin f w b) (h' : HasMellin g w c) :
    HasMellin (fun t => f t + g t) w (b+c) := by
  rw [← h.2,← h'.2]
  exact hasMellin_add h.1 h'.1

theorem right (h : Matches k e) (hw : edge k < w.re) :
    HasMellin (physical false χ k) w (continued k e w) := by
  rw [edge,max_lt_iff,max_lt_iff,max_lt_iff] at hw
  have he : HasMellin (e.physical k) w (e.transform k w) :=
    add (add (add (mode_mellin e.h₀ (p := 0) hw.1.1) (mode_mellin e.h₄ hw.1.2))
      (mode_mellin e.h₃ hw.2.1)) (mode_mellin e.h₂ hw.2.2)
  have hi := Tail.converges (exact_tail h 0) (show w ∈ region 0 from hw.1.1)
  have hm := hasMellin_add he.1 hi
  rw [show (fun t => e.physical k t + (physical false χ k t - e.physical k t)) =
      physical false χ k by funext;ring,he.2] at hm
  exact hm

def coefficient (e : Expansion) : Face → ℂ
  | .triple => e.F₄ 0
  | .radial => e.F₃ 0
  | .pair => e.F₂ 0

theorem residues (hk : Nonresonant k) (h : Matches k e) (f : Face) :
    HasResidue (continued k e) (root f k) (coefficient e f) := by
  have ht := Tail.analytic (exact_tail h ((root f k).re-1))
    (show root f k ∈ region ((root f k).re-1) from sub_one_lt (root f k).re)
  have hr : HasResidue (e.transform k) (root f k) (coefficient e f) := by
    obtain ⟨a,b,c⟩ := e.residues hk
    cases f
    · exact a
    · exact b
    · exact c
  simpa only [continued,transform,add_zero] using hr.add (zero_residue ht)

end Cue.ExteriorMellin
