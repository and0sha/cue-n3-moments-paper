import Cue.InversionTest

/-! # Invertible exponential weights

The choice e = 2 includes the Jacobian of inversion. The transpose of
the order-six operator will use e = 13 because the two coefficient
lists are related by degree-eleven reversal. -/
noncomputable section
namespace Cue.InversionWeight
open TopologicalSpace Filter Set DistributionTests DistributionAxis InversionTest Complex
open scoped Topology ContDiff

def logSlope (c : ℂ) (s : ℝ) := c - 2 * (Real.log s:ℂ)
def W (c e : ℂ) (k : ℂ) (s : ℝ) := exp (k*logSlope c s - e*(Real.log s:ℂ))

theorem logSmooth : Smooth (fun _ s => (Real.log s:ℂ)) := by
  intro z s hs
  exact ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.log hs.ne')

theorem slopeSmooth (c : ℂ) : Smooth (fun _ => logSlope c) := fun z s hs =>
  contDiffAt_const.sub (contDiffAt_const.mul (logSmooth z s hs))

theorem smooth (c e : ℂ) : Smooth (W c e) := fun z s hs =>
  Complex.contDiff_exp.contDiffAt.comp _
    ((contDiffAt_fst.mul (slopeSmooth c z s hs)).sub (contDiffAt_const.mul (logSmooth z s hs)))

def T (c e z : ℂ) : Test →ₗ[ℂ] Test where
  toFun := InversionTest.apply (smooth c e) z
  map_add' := by
    intro φ ψ
    exact TestFunction.ext (fun s => mul_add (W c e z s) (φ s⁻¹) (ψ s⁻¹))
  map_smul' := by
    intro d φ
    exact TestFunction.ext (fun s => mul_left_comm (W c e z s) d (φ s⁻¹))

theorem eval (c e z : ℂ) (φ : Test) (s : ℝ) :
    T c e z φ s = W c e z s * φ s⁻¹ := rfl

theorem inverse (c e z : ℂ) (φ : Test) : T (-c) e z (T c e z φ) = φ := by
  ext s
  rw [eval,eval,inv_inv,← mul_assoc,W,W,← exp_add]
  simp only [logSlope,Real.log_inv,ofReal_neg]
  ring_nf
  simp

theorem surj (c e z : ℂ) : Function.Surjective (T c e z) := fun φ =>
  ⟨T (-c) e z φ,by simpa only [neg_neg] using inverse (-c) e z φ⟩

theorem entire {g : ℂ → ℂ} (h : Differentiable ℂ g) :
    Differentiable ℂ (dslope g 0) := by
  intro z
  by_cases he : z = 0
  · subst z
    obtain ⟨_,hp⟩ := h.analyticAt 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  have hd := ((h z).sub_const (g 0)).div (differentiableAt_id.sub_const 0) (sub_ne_zero.mpr he)
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds he] with t ht
  simp only [dslope_of_ne _ ht,slope_def_field,Pi.div_apply,id_eq]

def R := dslope (dslope exp 0) 0

theorem regular : ContDiff ℝ ∞ R :=
  (Differentiable.contDiff (entire (entire (differentiable_exp (𝕜 := ℂ))))).restrict_scalars ℝ

theorem taylor (z : ℂ) : exp z = 1 + z + z^2 * R z := by
  have h := sub_smul_dslope exp 0 z
  have h' := sub_smul_dslope (dslope exp 0) 0 z
  simp only [sub_zero,smul_eq_mul,dslope_same,Complex.deriv_exp,exp_zero] at h h'
  unfold R
  linear_combination -h - z*h'

def first (c e : ℂ) (k : ℂ) (s : ℝ) := logSlope c s * W c e k s

def remainder (c e a : ℂ) (k : ℂ) (s : ℝ) :=
  (logSlope c s)^2 * R ((k-a)*logSlope c s) * W c e a s

theorem first_smooth (c e : ℂ) : Smooth (first c e) :=
  fun z s hs => (slopeSmooth c z s hs).mul (smooth c e z s hs)

theorem remainder_smooth (c e a : ℂ) : Smooth (remainder c e a) := by
  intro z s hs
  have hl := slopeSmooth c z s hs
  exact ((hl.pow 2).mul (regular.contDiffAt.comp _
    ((contDiffAt_fst.sub contDiffAt_const).mul hl))).mul
      ((InversionTest.smoothAt (smooth c e) a hs).comp (f := @Prod.snd ℂ ℝ) (z,s) contDiffAt_snd)

theorem expansion (c e a z : ℂ) (φ : Test) :
    T c e z φ = T c e a φ + (z-a) • InversionTest.apply (first_smooth c e) a φ +
      (z-a)^2 • InversionTest.apply (remainder_smooth c e a) z φ := by
  ext s
  change W c e z s * φ s⁻¹ = W c e a s * φ s⁻¹ + (z-a)*(first c e a s*φ s⁻¹) +
    (z-a)^2*(remainder c e a z s*φ s⁻¹)
  have he : W c e z s = exp ((z-a)*logSlope c s) * W c e a s := by
    rw [W,W,← exp_add]
    congr 1
    ring
  rw [he,taylor]
  unfold first remainder
  ring

end Cue.InversionWeight
