import Cue.ResiduePhysical

/-!
# Normalizations before evaluating the half-plane integrals

For the two scaled faces take the constant endpoint representatives
given by the geometric factors in §4.3. The angular cutoff remains
arbitrary. All three endpoint representatives are used only in the
chart identity, never as assumptions on the Frobenius coefficients.
The common unscaled face is left as A.
-/
noncomputable section
namespace Cue.ResidueNormalized

open Complex Filter Cone Frobenius Endpoint Connection Mellin MeasureTheory Set
open ResidueWindow ResiduePhysical
open scoped Topology Real

variable {k A : ℂ} {i : Bool} {χ ψ : ℝ → ℂ} {e left right : Expansion}

def profiles (k A : ℂ) (ψ : ℝ → ℂ) : Profiles where
  unscaled _ := A
  radial _ := (4:ℂ) ^ w₃ k * D k * angularFactor k
  pair _ := K * ((∫ t : ℝ in -π..π, (1 - ψ t) * Chord.chordPower k t) +
    (∫ a in Ioi 0, ψ (Cue.Cone.γ a) * Chord.coneDensity k a))
  h₄ := contDiff_const
  h₃ := contDiff_const
  h₂ := contDiff_const

def radialValue (i : Bool) (k : ℂ) := radialFactor k * Models.J i (w₃ k) k
def pairValue (i : Bool) (k : ℂ) := pairFactor k * Models.J i (w₂ k) k

/-- A physical local input for one sign. Its Mellin identity contains
the unevaluated transverse integrals, and its real expansion may be
only asymptotic to finite order. -/
structure Data (i : Bool) (k A : ℂ) (χ ψ : ℝ → ℂ) (e : Expansion) where
  b : ℝ
  bound : b < (w₄ k).re
  chart : Charts (profiles k A ψ) k i χ b
  jet : finite b (physical i χ k) k e

/-- A seventh-order error works on the entire initial strip. -/
theorem seven (hk : k.re < -1/2) : -7 < (w₄ k).re := by
  norm_num [w₄]
  linarith

/-- Sampling in the left half of the strip requires only order six. -/
theorem six (hk : k.re < -3/4) : -6 < (w₄ k).re := by
  norm_num [w₄]
  linarith

theorem values (hk : -1 < k.re) (hn : Nonresonant k) (hc : Continuous ψ)
    (hs : ∀ x, ψ (-x) = ψ x) (h : Data i k A χ ψ e) :
    e.F₄ 0 = A ∧ e.F₃ 0 = radialValue i k ∧ e.F₂ 0 = pairValue i k := by
  obtain ⟨h₄,h₃,h₂⟩ := extract h.chart hk h.bound hn h.jet
  refine ⟨h₄,?_,?_⟩
  · rw [h₃,radialValue,← Models.radial_eq]
    simp only [profiles,Models.radial,Models.continued]
    ring
  · rw [h₂,pairValue,← Models.pair_eq i hk hc hs]
    simp only [profiles,Models.pair,Models.continued]
    ring

/-- No nonzero profile values are required for either scaled ratio
or for equality on the unscaled face. -/
theorem comparison (hk : -1 < k.re) (hn : Nonresonant k) (hc : Continuous ψ)
    (hs : ∀ x, ψ (-x) = ψ x) (hl : Data true k A χ ψ left) (hr : Data false k A χ ψ right) :
    left.F₄ 0 = right.F₄ 0 ∧
    right.F₃ 0 ≠ 0 ∧ right.F₂ 0 ≠ 0 ∧
    left.F₃ 0 / right.F₃ 0 = 2*cos (π*k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π*k) := by
  obtain ⟨l₄,l₃,l₂⟩ := values hk hn hc hs hl
  obtain ⟨r₄,r₃,r₂⟩ := values hk hn hc hs hr
  rw [l₄,r₄,l₃,r₃,l₂,r₂]
  exact ⟨rfl,gammaRatios hn⟩

theorem pair_exterior (hk : -1 < k.re) (hn : Nonresonant k) (hc : Continuous ψ)
    (hs : ∀ x, ψ (-x) = ψ x) (hr : Data false k A χ ψ right) :
    right.F₂ 0 =
      (((2 / 3 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (2 : ℂ) ^ (2 * k + 5) /
        (4 * (π : ℂ) ^ 3) * beta Gamma (k + 5 / 2) (1 / 2) *
        beta Gamma (1 / 2) (-k - 1 / 2) * beta Gamma (3 / 2) (-2*k - 5/2) :=
  (values hk hn hc hs hr).2.2.trans (pairExterior k)

/-- With the first exterior normalization in (4.3), the first
denominator is nonzero as well. -/
theorem ratios (hk : -1 < k.re) (hn : Nonresonant k) (hc : Continuous ψ)
    (hs : ∀ x, ψ (-x) = ψ x) (hl : Data true k A χ ψ left) (hr : Data false k A χ ψ right)
    (h₄ : right.F₄ 0 = firstExterior k) :
    left.F₄ 0 / right.F₄ 0 = 1 ∧
    left.F₃ 0 / right.F₃ 0 = 2*cos (π*k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π*k) := by
  obtain ⟨he,_,_,h⟩ := comparison hk hn hc hs hl hr
  exact ⟨by rw [he,h₄,div_self (firstExterior_ne hn)],h⟩

end Cue.ResidueNormalized
