import Cue.Physical

/-! # The Weyl power base is nonzero almost everywhere

For fixed angles the derivative of the monic cubic has at most two
roots. Two distinct zeros determine the sum of the two radii.
-/
noncomputable section
namespace Cue.PairNextAE
open MeasureTheory Set ZeroLocus Torus Physical

def rad (t : ℝ) := (Real.exp (-t/2):ℂ)

theorem injective : Function.Injective rad := by
  intro t s h
  have he : Real.exp (-t/2) = Real.exp (-s/2) := Complex.ofReal_injective h
  have hh := Real.exp_injective he
  linarith

theorem roots {t s : ℝ} {a : Angles} (ht : A (t,a) = 0) (hs : A (s,a) = 0)
    (hne : t ≠ s) : 3*(rad t + rad s) = 2*e₁ (0,a) := by
  have hh (r : ℝ) (hr : A (r,a) = 0) :
      3*(rad r)^2 - 2*rad r*e₁ (0,a) + e₂ (0,a) = 0 := by
    rw [scaled_cubic,(cubic_deriv _ _).deriv] at hr
    exact (mul_eq_zero.mp hr).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (rad t-rad s) * (3*(rad t+rad s)-2*e₁ (0,a)) = 0 by
    linear_combination hh t ht - hh s hs)).resolve_left
  exact sub_ne_zero.mpr (injective.ne hne)

theorem fixed (a : Angles) : ∀ᵐ t : ℝ, A (t,a) ≠ 0 := by
  by_cases h : ∃ s, A (s,a) = 0
  · obtain ⟨s,hs⟩ := h
    have hne (r : ℝ) : ∀ᵐ t : ℝ, t ≠ r := by rw [ae_iff]; simp
    by_cases h' : ∃ u, A (u,a) = 0 ∧ u ≠ s
    · obtain ⟨u,hu,hus⟩ := h'
      filter_upwards [hne s, hne u] with t hts htu
      intro ht
      have he := (roots ht hs hts).trans (roots hu hs hus).symm
      exact htu (injective (add_right_cancel (mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) he)))
    · filter_upwards [hne s] with t hts
      exact fun ht => h' ⟨t,ht,hts⟩
  exact Filter.Eventually.of_forall (fun t ht => h ⟨t,ht⟩)

theorem nonzero : ∀ᵐ p : Point, A p ≠ 0 := by
  have hm : MeasurableSet {p : Point | A p ≠ 0} :=
    (isClosed_eq (smooth_A (n := 1)).continuous continuous_const).measurableSet.compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  exact (Measure.ae_ae_comm (p := fun t a => A (t,a) ≠ 0) hm).mpr
    (Filter.Eventually.of_forall fixed)

theorem weak (l r : ℝ) : ∀ᵐ p ∂volume.restrict (Icc l r ×ˢ cube),
    ‖A p‖ ^ 2 * Real.exp (-2*p.1) ≠ 0 := by
  filter_upwards [ae_restrict_of_ae nonzero] with p h
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr h)) (Real.exp_pos _).ne'

end Cue.PairNextAE
