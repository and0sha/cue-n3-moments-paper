import Cue.WallDifference
import Cue.WallCompare

/-! # Absolute control of the interior excess by positivity -/
noncomputable section
namespace Cue.WallInside
open Filter Set MeasureTheory Complex ResiduePhysical WeylCutoff WallDifference
open scoped Topology

variable {b α : ℝ}

theorem physical_nonneg (i : Bool) (b t : ℝ) : 0 ≤ (physical i χ b t).re := by
  rw [MellinPositive.positive,ofReal_re]
  exact norm_nonneg _

theorem inner (b t : ℝ) :
    (physical true χ b t).re = Real.smoothTransition (2-4*t) * (Physical.original b (1-t)).re := by
  simp [physical,Strip.physical,χ,sign,sub_eq_add_neg]

theorem outer (b t : ℝ) :
    (physical false χ b t).re = Real.smoothTransition (2-4*t) * (Physical.original b (1+t)).re := by
  simp [physical,Strip.physical,χ,sign]

theorem positive (hb : -1 < b) (hb' : b < 0) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), diff b t = (‖diff b t‖:ℂ) := by
  have hm := (ae_restrict_iff' measurableSet_Ioo).mp (WallCompare.moment hb hb')
  filter_upwards [ae_restrict_of_ae hm,ae_restrict_mem measurableSet_Ioi] with t ht ht'
  have hn : (physical false χ b (4*t)).re ≤ (physical true χ b t).re := by
    by_cases h : t < 1/4
    · rw [outer,inner]
      have hr : 0 ≤ (Physical.original b (1+4*t)).re := by
        rw [MellinPositive.positive_integral,ofReal_re]
        exact mul_nonneg MellinPositive.c_pos.le (integral_nonneg fun _ => norm_nonneg _)
      have hp : 0 < t := ht'
      exact mul_le_mul (Real.smoothTransition.monotone (by linarith))
        (ht ⟨hp,h⟩) hr (Real.smoothTransition.nonneg _)
    · rw [show physical false χ b (4*t) = 0 by
        simp [physical,Strip.physical,away (by linarith : 1/2 ≤ 4*t)],zero_re]
      exact physical_nonneg _ _ _
  rw [MellinPositive.positive true,MellinPositive.positive false,ofReal_re,ofReal_re] at hn
  simp only [diff]
  rw [MellinPositive.positive true,MellinPositive.positive false,← ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hn)]

theorem absolute (hb : -1 < b) (hb' : b < 0) (ha : 0 < α) (ha' : α < edge b) :
    IntegrableOn (fun t : ℝ => t^(-1-α) * ‖diff b t‖) (Ioi 0) :=
  small hb (positive hb hb') ha ha'

def gap (k : ℂ) (t : ℝ) := Physical.original k (1-t) - Physical.original k (1+4*t)

theorem near (k : ℂ) {t : ℝ} (ht : t < 1/16) : diff k t = gap k t := by
  have h (u : ℝ) (hu : u ≤ 1/4) : χ u = 1 := by
    simp [χ,Real.smoothTransition.one_of_one_le (show 1 ≤ 2-4*u by linarith)]
  simp [gap,diff,physical,Strip.physical,h t (by linarith),h (4*t) (by linarith),sign,sub_eq_add_neg]

end Cue.WallInside
