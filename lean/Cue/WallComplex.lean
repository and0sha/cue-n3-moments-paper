import Cue.WallCompare

/-!
# A positive majorant for the complex difference across the wall

For b < 0, b < Re k, write x^k as a function of x^b. On every bounded
interval of positive x the derivative in that variable is uniformly
bounded, even as x tends to zero.
-/
noncomputable section
namespace Cue.WallComplex
open Complex Physical WeylAE WallSmooth MeasureTheory Set Filter Torus
open ZeroLocus hiding B D weight
open scoped Real

variable {k : ℂ} {b : ℝ}

theorem power (hb : b < 0) (hk : b < k.re) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ M →
      ‖(x:ℂ)^k - (y:ℂ)^k‖ ≤ C * (x^b-y^b) := by
  let q := k / b
  let F (u : ℝ) := (u:ℂ)^q
  let S := Ici (M^b)
  have hp (u : ℝ) (hu : u ∈ S) : 0 < u := (Real.rpow_pos_of_pos hM b).trans_le hu
  have he (x : ℝ) (hx : 0 < x) : F (x^b) = (x:ℂ)^k := by
    unfold F
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx b).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log (Real.rpow_pos_of_pos hx b).le,
      ← ofReal_log hx.le,Real.log_rpow hx,ofReal_mul]
    congr 1
    unfold q
    field_simp [ofReal_ne_zero.mpr hb.ne]
  have hq : (q-1).re ≤ 0 := by
    rw [sub_re,one_re,show q = k/b from rfl,div_ofReal_re]
    exact sub_nonpos.mpr ((div_le_iff_of_neg hb).mpr (by linarith))
  let C := ‖q‖ * (M^b)^(q-1).re
  have hd (u : ℝ) (hu : u ∈ S) :
      HasDerivWithinAt F (q*(u:ℂ)^(q-1)) S u := by
    by_cases h : q = 0
    · simp only [F,h,cpow_zero,zero_mul]
      exact (hasDerivAt_const _ _).hasDerivWithinAt
    exact (hasDerivAt_ofReal_cpow_const (hp u hu).ne' h).hasDerivWithinAt
  have hl (u : ℝ) (hu : u ∈ S) : ‖q*(u:ℂ)^(q-1)‖ ≤ C := by
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hp u hu)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM b) hu hq) (norm_nonneg _)
  refine ⟨C,fun x y hx hxy hy => ?_⟩
  have h₁ : y^b ∈ S := Real.rpow_le_rpow_of_nonpos (hx.trans_le hxy) hy hb.le
  have h₂ := Real.rpow_le_rpow_of_nonpos hx hxy hb.le
  have h₃ : x^b ∈ S := le_trans (show M^b ≤ y^b from h₁) h₂
  have h := (convex_Ici (M^b)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hl h₁ h₃
  rw [he x hx,he y (hx.trans_le hxy),Real.norm_of_nonneg (sub_nonneg.mpr h₂)] at h
  exact h

theorem weight_bound (hb : b < 0) (hk : b < k.re) :
    ∃ C : ℝ, ∀ t ∈ Ioo (0:ℝ) (1/4), ∀ a ∈ cube, B (1-t) a ≠ 0 →
      ‖weight k (1-t) a - weight k (1+4*t) a‖ ≤
        C * (‖weight b (1-t) a‖ - ‖weight b (1+4*t) a‖) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2) |>.prod cube_compact).exists_bound_of_continuousOn
    smooth_base.continuous.continuousOn
  obtain ⟨C,hC⟩ := power hb hk (show 0 < max 1 M by positivity)
  refine ⟨C,fun t ht a ha hn => ?_⟩
  have hx : 0 < B (1-t) a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
  have hy := WallCompare.compare a ht.1 ht.2
  have hM' := hM (1+4*t,a) ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,ha⟩
  rw [base_eq (by linarith [ht.1]),Real.norm_of_nonneg (hx.trans_le hy).le] at hM'
  simp only [weight,← sub_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,
    norm_cpow_eq_rpow_re_of_pos (hx.trans_le hy),ofReal_re]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _ _ hx hy (hM'.trans (le_max_right _ _))) (norm_nonneg _)

theorem compare (hb : -1 < b) (hb' : b < 0) (hb'' : b < k.re) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (1/4)),
      ‖Physical.original k (1-t) - Physical.original k (1+4*t)‖ ≤
        C * (Physical.original b (1-t) - Physical.original b (1+4*t)).re := by
  obtain ⟨C,hC⟩ := weight_bound hb' hb''
  refine ⟨C,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae WallCompare.nonzero,
    ae_restrict_of_ae (WallPhysical.almost_good true)] with t ht hn hg
  have hs : 0 < 1-t := by linarith [ht.2]
  have hp : 1 < 1+4*t := by linarith [ht.1]
  have hi (z : ℂ) : IntegrableOn (weight z (1+4*t)) cube := by
    have h := Physical.original_integrable (k := z) (t := -Real.log (1+4*t))
      (.inr (neg_neg_of_pos (Real.log_pos hp)))
    rw [neg_neg,Real.exp_log (by linarith)] at h
    exact h
  have hg' : Good (1-t) := by
    simpa [ResiduePhysical.sign,sub_eq_add_neg] using hg (by simp [ResiduePhysical.sign];linarith)
  have hm : IntegrableOn (weight b (1-t)) cube := (hg' b hb).1
  have hk : IntegrableOn (weight k (1-t)) cube := (hg' k (hb.trans hb'')).1
  have he := norm_integral_le_of_norm_le
    (f := fun a => weight k (1-t) a - weight k (1+4*t) a)
    ((hm.norm.sub (hi b).norm).const_mul C)
    (((ae_restrict_mem cube_compact.measurableSet).and (hn hs)).mono fun a ha =>
      hC t ht a ha.1 ha.2)
  rw [integral_sub hk (hi k),integral_const_mul] at he
  simp only [Pi.sub_apply] at he
  rw [integral_sub hm.norm (hi b).norm] at he
  rw [MellinPositive.positive_integral b,MellinPositive.positive_integral b,sub_re,ofReal_re,ofReal_re]
  change ‖normFactor * (∫ a in cube, weight k (1-t) a) -
    normFactor * (∫ a in cube, weight k (1+4*t) a)‖ ≤ _
  rw [← mul_sub,norm_mul,show normFactor = (MellinPositive.c:ℂ) by
    unfold normFactor MellinPositive.c;push_cast;rfl,Complex.norm_of_nonneg MellinPositive.c_pos.le]
  exact (mul_le_mul_of_nonneg_left he MellinPositive.c_pos.le).trans_eq (by ring)

end Cue.WallComplex
