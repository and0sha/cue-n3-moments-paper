import Cue.MellinTransform

/-!
# The original transverse integral and the scaled Mellin model

In the common strip of Section 4.3 the plus and minus models can be
computed by ordinary integration.  First integrate the transverse variable
on the full real line.  The one exceptional fibre on the minus side has
outer measure zero.  To justify the product integral we repeat the formula
with real parts of the exponents for the norm of the integrand.
-/

noncomputable section
namespace Cue.Mellin

open Complex MeasureTheory Set

/-- Substitute `y = t²` in the positive half of the unit-scale fibre. -/
private theorem transverse_half {k : ℂ} (hk : k.re < -1 / 2) :
    (∫ t : ℝ in Ioi 0, ((↑(t^2 + 1 : ℝ) : ℂ) ^ k)) = 1 / 2 * transverse k := by
  have hb := (plus_integral (w := 1 / 2) (n := k) (by norm_num) (by norm_num; linarith)).2
  have he : -(1 / 2 : ℂ) - k = -k - 1 / 2 := by ring
  rw [he, ← beta_eq_integral (by norm_num) (by norm_num; linarith)] at hb
  rw [transverse, ← hb, ← integral_const_mul,
    ← integral_comp_rpow_Ioi_of_pos (p := 1 / 2) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 0 ≤ y := (mem_Ioi.mp hy).le
  dsimp
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hy', ofReal_mul, ofReal_cpow hy']
  push_cast
  rw [add_comm (y : ℂ)]
  ring

private theorem transverse_ne_of_lt {k : ℂ} (hk : k.re < -1 / 2) :
    transverse k ≠ 0 := by
  unfold transverse beta
  apply div_ne_zero
  · exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num))
      (Gamma_ne_zero_of_re_pos (by norm_num; linarith))
  · exact Gamma_ne_zero_of_re_pos (by norm_num; linarith)

private theorem transverse_unit {k : ℂ} (hk : k.re < -1 / 2) :
    (∫ t : ℝ, (↑(t^2 + 1 : ℝ) : ℂ) ^ k) = transverse k := by
  have half := transverse_half hk
  have hi : IntegrableOn (fun t : ℝ => (↑(t^2 + 1 : ℝ) : ℂ) ^ k) (Ioi 0) := by
    by_contra h
    exact mul_ne_zero (by norm_num) (transverse_ne_of_lt hk) (half.symm.trans (integral_undef h))
  have hi' : IntegrableOn (fun t : ℝ => (↑(t^2 + 1 : ℝ) : ℂ) ^ k) (Ici (-0)) := by
    rw [neg_zero, integrableOn_Ici_iff_integrableOn_Ioi]; exact hi
  have hj := hi'.comp_neg_Iic
  simp only [neg_sq] at hj
  have h := hi.union hj
  rw [← compl_Ioi, union_compl_self, integrableOn_univ] at h
  rw [← integral_add_compl (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi) h, compl_Ioi]
  have hf := integral_comp_neg_Ioi 0 (fun t : ℝ => (↑(t^2 + 1 : ℝ) : ℂ) ^ k)
  simp only [neg_zero, neg_sq] at hf
  rw [← hf, half]
  ring

/-- The transverse section of the scaled integrand. -/
def fibre (k : ℂ) (a t : ℝ) := (↑(t^2 + a^2) : ℂ) ^ k

/-- Evaluation of the transverse integral. The power of the scale uses
its absolute value, also when the section crosses the minus-side zero. -/
theorem transverse_original {k : ℂ} (hk : k.re < -1 / 2) {a : ℝ} (ha : a ≠ 0) :
    (∫ t : ℝ, fibre k a t) = (↑|a| : ℂ) ^ (2*k + 1) * transverse k := by
  have hae : (↑|a| : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr ha).ne'
  have scale (x : ℝ) : fibre k a (|a| * x) =
      (↑|a| : ℂ) ^ (2*k) * (↑(x^2 + 1 : ℝ) : ℂ) ^ k := by
    have h2 : (↑|a| : ℂ) ^ (2*k) = (↑(|a|^2) : ℂ) ^ k := by
      simpa using cpow_mul_ofReal_nonneg (abs_nonneg a) (2 : ℝ) k
    rw [fibre, show (|a| * x)^2 + a^2 = |a|^2 * (x^2+1) by
      rw [mul_pow, sq_abs]; ring, ofReal_mul, mul_cpow_ofReal_nonneg (sq_nonneg _)
        (by positivity), h2]
  have hc := Measure.integral_comp_mul_left (fibre k a) |a|
  simp_rw [scale, integral_const_mul, transverse_unit hk, abs_inv, abs_abs,
    real_smul, ofReal_inv] at hc
  rw [cpow_add _ _ hae, cpow_one]
  have hh := congrArg (fun z : ℂ => (↑|a| : ℂ) * z) hc.symm
  dsimp only at hh
  rw [mul_inv_cancel_left₀ hae] at hh
  rw [hh]
  ring

theorem transverse_integrable {k : ℂ} (hk : k.re < -1 / 2) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fibre k a) := by
  by_contra h
  have hne := cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr (abs_pos.mpr ha).ne') : (↑|a| : ℂ) ≠ 0 ∨ 2*k + 1 = 0)
  exact mul_ne_zero hne (transverse_ne_of_lt hk)
    ((transverse_original hk ha).symm.trans (integral_undef h))

/-- Weighted half-plane integrand in the order (Mellin variable, transverse
variable). Use `g y = 1 + y` or `g y = 1 - y`. -/
def scaledKernel (k w : ℂ) (c : ℝ) (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  (z.1 : ℂ) ^ (w - 1) * fibre k (c * g z.1) z.2

/-- Integrating on this product directly makes the treatment of the
exceptional section on the minus side independent of any assigned value. -/
def halfPlane : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- The common multiplier for the transverse section of a scaled model. -/
def transverseScale (k : ℂ) (c : ℝ) :=
  (c : ℂ) ^ (2 * k + 1) * transverse k

private theorem scaled_fibre {k : ℂ} (hk : k.re < -1 / 2) (w : ℂ) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} {y : ℝ} (hg : g y ≠ 0) :
    (∫ t, scaledKernel k w c g (y, t)) = transverseScale k c *
      ((y : ℂ) ^ (w - 1) * (↑|g y| : ℂ) ^ (2*k + 1)) := by
  simp only [scaledKernel, transverseScale]
  rw [integral_const_mul, transverse_original hk (mul_ne_zero hc.ne' hg),
    abs_mul, abs_of_pos hc, ofReal_mul, mul_cpow_ofReal_nonneg hc.le (abs_nonneg _)]
  ring

private theorem scaled_measurable (k w : ℂ) (c : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (scaledKernel k w c g) := by
  unfold scaledKernel fibre
  fun_prop

private theorem fibre_norm {k : ℂ} (hk : k.re < -1 / 2) {a : ℝ} (ha : a ≠ 0) :
    (∫ t, ‖fibre k a t‖) = |a| ^ (2 * k.re + 1) * (transverse k.re).re := by
  have hp (t : ℝ) : 0 < t ^ 2 + a ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ha)
  have he (t : ℝ) : (↑‖fibre k a t‖ : ℂ) = fibre (k.re : ℂ) a t := by
    unfold fibre
    rw [norm_cpow_eq_rpow_re_of_pos (hp t), ofReal_cpow (hp t).le]
  have h := transverse_original (k := k.re) hk ha
  simp_rw [← he, integral_complex_ofReal] at h
  rw [show 2 * (k.re : ℂ) + 1 = ↑(2 * k.re + 1 : ℝ) by push_cast; rfl,
    ← ofReal_cpow (abs_nonneg _)] at h
  simpa using congrArg Complex.re h

private theorem scaled_norm {k : ℂ} (hk : k.re < -1 / 2) (w : ℂ) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} {y : ℝ} (hg : g y ≠ 0) :
    (∫ t, ‖scaledKernel k w c g (y, t)‖) =
      (c ^ (2 * k.re + 1) * (transverse k.re).re) *
        ‖(y : ℂ) ^ (w - 1) * (↑|g y| : ℂ) ^ (2*k + 1)‖ := by
  simp only [scaledKernel, norm_mul, integral_const_mul]
  rw [fibre_norm hk (mul_ne_zero hc.ne' hg), abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _),
    norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hg), show (2*k+1).re = 2 * k.re + 1 by norm_num]
  ring

/-- Absolute convergence and reduction by Fubini. The last premise
concerns the ordinary one-dimensional Mellin integral, proved for
the two affine functions below. -/
theorem scaled_reduction {k w : ℂ} (hk : k.re < -1 / 2) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ᵐ y ∂volume.restrict (Ioi 0), g y ≠ 0)
    (hi : IntegrableOn (fun y : ℝ =>
      (y : ℂ) ^ (w - 1) * (↑|g y| : ℂ) ^ (2*k + 1)) (Ioi 0)) :
    Integrable (scaledKernel k w c g) halfPlane ∧
      (∫ z, scaledKernel k w c g z ∂halfPlane) = transverseScale k c *
        (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (w - 1) * (↑|g y| : ℂ) ^ (2*k + 1)) := by
  have hh : Integrable (scaledKernel k w c g) halfPlane := by
    unfold halfPlane
    apply (integrable_prod_iff (scaled_measurable k w c hm).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hg] with y hy
      exact (transverse_integrable hk (mul_ne_zero hc.ne' hy)).const_mul ((y : ℂ) ^ (w - 1))
    · refine ((Integrable.norm hi).const_mul
        (c ^ (2 * k.re + 1) * (transverse k.re).re)).congr ?_
      filter_upwards [hg] with y hy
      exact (scaled_norm hk w hc hy).symm
  refine ⟨hh, ?_⟩
  unfold halfPlane at hh ⊢
  rw [integral_prod _ hh, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  exact scaled_fibre hk w hc hy

/-- Original two-dimensional Mellin integrals in the common strip
`-1 < Re k < -1/2`, `0 < Re w < -2 Re k - 1`. The upper bound on
`Re k` follows from the two inequalities on `Re w`. -/
theorem halfPlane_models {k w : ℂ} (hk : -1 < k.re) (hw : 0 < w.re)
    (ht : w.re < -2 * k.re - 1) {c : ℝ} (hc : 0 < c) :
    (Integrable (scaledKernel k w c (fun y => 1 + y)) halfPlane ∧
      (∫ z, scaledKernel k w c (fun y => 1 + y) z ∂halfPlane) =
        transverseScale k c * Jplus Gamma w (p k)) ∧
    (Integrable (scaledKernel k w c (fun y => 1 - y)) halfPlane ∧
      (∫ z, scaledKernel k w c (fun y => 1 - y) z ∂halfPlane) =
        transverseScale k c * Jminus Gamma w (p k)) := by
  have hk' : k.re < -1 / 2 := by linarith
  obtain ⟨⟨hp, ep⟩, ⟨hm, em⟩⟩ := mellin_models hk hw ht
  have pos : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0), 1 + y ≠ 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    exact (add_pos zero_lt_one (mem_Ioi.mp hy)).ne'
  have neg : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0), 1 - y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    have hset : {y : ℝ | ¬1 - y ≠ 0} = {1} := by
      ext y
      rw [mem_setOf_eq, ne_eq, not_not, sub_eq_zero, mem_singleton_iff, eq_comm]
    rw [hset, measure_singleton]
  rw [← ep, ← em]
  exact ⟨scaled_reduction hk' hc (g := fun y => 1 + y) (by fun_prop) pos hp,
    scaled_reduction hk' hc (g := fun y => 1 - y) (by fun_prop) neg hm⟩

/-- The two ordinary integrals just evaluated have these meromorphic
extensions to the full Mellin plane. -/
theorem halfPlane_meromorphic (k : ℂ) (c : ℝ) :
    Meromorphic (fun w => transverseScale k c * Jplus Gamma w (p k)) ∧
    Meromorphic (fun w => transverseScale k c * Jminus Gamma w (p k)) := by
  have h : Meromorphic (fun _ : ℂ => transverseScale k c) :=
    fun _ => analyticAt_const.meromorphicAt
  exact ⟨fun w => (h w).mul ((split_meromorphic k).1 w),
    fun w => (h w).mul ((split_meromorphic k).2 w)⟩

end Cue.Mellin
