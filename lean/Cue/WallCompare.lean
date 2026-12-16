import Cue.WallMonotone
import Cue.MellinPositive

/-!
# A comparison across the wall

Reflect the radius around one. Only odd terms in the expansion of
the squared modulus need to be checked, after which exterior
monotonicity gives an affine comparison in the squared radius.
-/
noncomputable section
namespace Cue.WallCompare
open Complex Physical PairChart WeylAE WallMonotone MeasureTheory Filter Set Torus
open ZeroLocus hiding B D
open scoped Real

theorem reflected {x y z : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) (hz : 0 ≤ z.re)
    {h : ℝ} (hh : 0 ≤ h) :
    ‖E (x+(-h:ℝ)) (y+(-h:ℝ)) (z+(-h:ℝ))‖^2 ≤ ‖E (x+h) (y+h) (z+h)‖^2 := by
  have hp : 0 ≤ P x y z := by unfold P; positivity
  have hl : 0 ≤ WallMonotone.linear x y z := by
    have h₁ := Q_nonneg y.im z.im
    have h₂ := Q_nonneg z.im x.im
    have h₃ := Q_nonneg x.im y.im
    unfold WallMonotone.linear
    positivity
  rw [increment,increment]
  linarith only [mul_nonneg hl hh,
    mul_nonneg (show 0 ≤ x.re+y.re+z.re by positivity) (pow_nonneg hh 3)]

theorem compare (a : Angles) {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) :
    B (1-t) a ≤ B (1+4*t) a := by
  let h := 1 - √(1-t)
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  have hh : 0 ≤ h := sub_nonneg.mpr (by simpa using Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith))
  have hh' : h ≤ t := by
    unfold h
    nlinarith [Real.sqrt_nonneg (1-t)]
  have hnon (u : ℝ) : 0 ≤ ((1:ℂ) - unit u).re := by
    rw [sub_re,one_re]
    exact sub_nonneg.mpr ((re_le_norm _).trans (unit_norm u).le)
  have hcomp := reflected (hnon a.1) (hnon a.2.1) (hnon a.2.2) hh
  have h₁ (u : ℝ) : (1:ℂ) - unit u + ((-h:ℝ):ℂ) = (√(1-t):ℂ) - unit u := by
    unfold h
    push_cast
    ring
  have h₂ (u : ℝ) : (1:ℂ) - unit u + (h:ℂ) = ((1+h:ℝ):ℂ) - unit u := by
    push_cast
    ring
  simp only [h₁,h₂] at hcomp
  have hlo : 1 ≤ (1+h)^2 := by nlinarith
  have hup : (1+h)^2 ≤ 1+4*t := by nlinarith
  apply le_trans _ (WallMonotone.mono a hlo hup)
  simp only [B,deriv_norm,cubic_eq,Real.sqrt_sq (show 0 ≤ 1+h by linarith)]
  exact hcomp

theorem nonzero : ∀ᵐ t : ℝ, 0 < 1-t →
    ∀ᵐ a ∂volume.restrict cube, B (1-t) a ≠ 0 := by
  let S (s : ℝ) := ∀ᵐ a ∂volume.restrict cube, B s a ≠ 0
  have h : ∀ᵐ u : ℝ, S (WeylStrip.rad u) := by
    have hn := PairNextAE.nonzero
    rw [Measure.volume_eq_prod] at hn
    filter_upwards [Measure.ae_ae_of_ae_prod hn] with u hu
    unfold S
    filter_upwards [ae_restrict_of_ae hu] with a ha
    have he : B (WeylStrip.rad u) a = ‖A (u,a)‖^2 * Real.exp (-2*u) :=
      (Physical.weak_base (u,a)).symm
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (Real.exp_pos _).ne'
  let f (u : ℝ) := 1-WeylStrip.rad u
  have hd : Differentiable ℝ f := by unfold f WeylStrip.rad;fun_prop
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn (ae_iff.mp h)
  rw [ae_iff]
  apply measure_mono_null _ hi
  intro t ht
  obtain ⟨hp,hn⟩ := Classical.not_imp.mp ht
  have he : WeylStrip.rad (-Real.log (1-t)) = 1-t := by
    simp only [WeylStrip.rad,neg_neg,Real.exp_log hp]
  exact ⟨-Real.log (1-t),show ¬ S (WeylStrip.rad (-Real.log (1-t))) by rwa [he],
    by simp [f,he]⟩

theorem moment {b : ℝ} (hb : -1 < b) (hb' : b < 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (1/4)),
      (Physical.original b (1+4*t)).re ≤ (Physical.original b (1-t)).re := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae nonzero,
    ae_restrict_of_ae (WallPhysical.almost_good true)] with t ht hn hg
  have hs : 0 < 1-t := by linarith [ht.2]
  have hp : 1 < 1+4*t := by linarith [ht.1]
  have hi : IntegrableOn (WallSmooth.weight b (1+4*t)) cube := by
    have h := Physical.original_integrable (k := b) (t := -Real.log (1+4*t))
      (.inr (neg_neg_of_pos (Real.log_pos hp)))
    rw [neg_neg,Real.exp_log (by linarith)] at h
    exact h
  have hg' : Good (1-t) := by
    simpa [ResiduePhysical.sign,sub_eq_add_neg] using hg (by simp [ResiduePhysical.sign];linarith)
  simp only [MellinPositive.positive_integral,ofReal_re]
  apply mul_le_mul_of_nonneg_left _ MellinPositive.c_pos.le
  refine integral_mono_ae hi.norm (hg' b hb).1.norm ?_
  filter_upwards [hn hs] with a ha
  have hx : 0 < B (1-t) a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
  simp only [WallSmooth.weight,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,
    norm_cpow_eq_rpow_re_of_pos (WallMonotone.pos a hp),ofReal_re]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx
    (compare a ht.1 ht.2) hb'.le) (norm_nonneg _)

end Cue.WallCompare
