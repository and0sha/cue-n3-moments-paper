import Cue.WallTrace
import Cue.AngleZero

/-! # Angular null sets at every fixed interior radius

Specialize the common zero-set argument for complex evaluation points
to the coordinates of the interior estimates at the unit circle. -/
noncomputable section
namespace Cue.BasisZero
open PairChart MeasureTheory Set Filter Complex Physical WeylAE
open ZeroLocus hiding D B
open scoped Topology

theorem unit_ae (c : ℂ) : ∀ᵐ x : ℝ, unit x ≠ c := AngleZero.unit_ae c

theorem fixed {s : ℝ} (hs : s < 1) (a b : ℝ) :
    ∀ᵐ x : ℝ, B s (a,b,x) ≠ 0 := by
  let r := Real.sqrt s
  have hr : r < 1 := by unfold r; exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa)
  have ne (t : ℝ) : unit t ≠ (r:ℂ) := by
    intro h
    have hh := congrArg norm h
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),unit_norm] at hh
    exact hr.ne hh.symm
  filter_upwards [AngleZero.fixed (r:ℂ) (a := a) (b := b) (ne a) (ne b)] with t ht
  rw [B,deriv_norm]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr ht)

theorem angular {s : ℝ} (_hs : s < 1) : ∀ᵐ a, B s a ≠ 0 := by
  filter_upwards [AngleZero.angular (Real.sqrt s)] with a ha
  rw [B,deriv_norm]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)

end Cue.BasisZero
