import Cue.JetInnerAngular

/-! Exact radial and angular factorization for every separated jet,
with a smooth radial multiplier and both endpoints of the v-integral. -/
noncomputable section
namespace Cue.JetInnerFactor

open Complex Set Filter MeasureTheory Cone Mellin Endpoint ResidueTerms JetInnerAngular
open scoped Topology ContDiff

variable {z k p w : ℂ} {j : ℕ} {L : ℝ} {f : ℝ → ℂ}

def radialM (f : ℝ → ℂ) (L : ℝ) (z : ℂ) := (L:ℂ)^z * ac (fun x => f (L*x)) z

def A (k : ℂ) (j : ℕ) (w : ℂ) := 2*(w-w₃ k) + j
def B (k : ℂ) (j : ℕ) (w : ℂ) := w-w₂ k + j

def ra (f : ℝ → ℂ) (z : ℂ) (a : ℝ) := (a:ℂ)^(z-1) * f a
def av (z : ℂ) (v : ℝ) := (v:ℂ)^(z-1) * (Real.sqrt (2-v):ℂ)

def separated (f : ℝ → ℂ) (k : ℂ) (j : ℕ) (c w : ℂ) (b : InnerFactor.Z) :=
  IContControl.weight k w b (((b.1*b.2:ℝ):ℂ)^j * (c * f b.1))

def productM (f : ℝ → ℂ) (L : ℝ) (k : ℂ) (j : ℕ) (C : ℂ → ℂ) (w : ℂ) :=
  C w * (angularM (B k j w) * radialM f L (A k j w))

theorem smooth (hf : ContDiff ℝ ∞ f) (L : ℝ) : ContDiff ℝ ∞ (fun x => f (L*x)) :=
  hf.comp (contDiff_const.mul contDiff_id)

theorem radial_integral (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hz : 0 < z.re) :
    (∫ a in Ioo 0 L, ra f z a) = radialM f L z := by
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (ra f z) hl.ne'
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le hl.le,
    integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,real_smul,ofReal_inv] at he
  have hn := ofReal_ne_zero.mpr hl.ne'
  have hh := congrArg (fun y : ℂ => (L:ℂ)*y) he
  dsimp only at hh
  rw [mul_inv_cancel_left₀ hn] at hh
  rw [radialM,ac_eq_raw (smooth hf L) hz,raw,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← hh]
  simp only [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change (L:ℂ) * ra f z (L*x) = _
  rw [ra,ofReal_mul,mul_cpow_ofReal_nonneg hl.le hx.1.le,
    cpow_sub _ _ hn,cpow_one]
  field_simp

theorem angular_int (hz : 0 < z.re) :
    (∫ v : ℝ in Ioo 0 2, av z v) = angularM z := by
  rw [← angular_integral hz]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  rw [av,sqrt_eq (sub_nonneg.mpr hx.2.le),ofReal_sub,ofReal_ofNat]

theorem int_ra (hf : Continuous f) (hl : 0 < L) (hz : 0 < z.re) :
    IntegrableOn (ra f z) (Ioo 0 L) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le]
  exact (intervalIntegral.intervalIntegrable_cpow' (r := z-1)
    (by norm_num; linarith)).mul_continuousOn hf.continuousOn

theorem int_av (hz : 0 < z.re) : IntegrableOn (av z) (Ioo 0 2) :=
  int_ra (f := fun v => (Real.sqrt (2-v):ℂ)) (by fun_prop) (by norm_num) hz

theorem split {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (f : ℝ → ℂ) (k : ℂ) (j : ℕ) (c w : ℂ) :
    separated f k j c w (a,v) = c * (ra f (A k j w) a * av (B k j w) v) := by
  have hh := Cone.scaled_weight k w a v ha hv
  dsimp only [separated,IContControl.weight,Outer.weighted,ra,av,A,B]
  rw [Real.sqrt_mul hv.le,ofReal_mul,sqrt_eq hv.le,
    show 2*(w-w₃ k)+j-1 = 6*k+9+2*w+j by unfold w₃; ring,
    show w-w₂ k+j-1 = 2*k+3/2+w+j by unfold w₂; ring,
    cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'),cpow_add _ _ (ofReal_ne_zero.mpr hv.ne'),
    cpow_natCast,cpow_natCast]
  have he : ((a*v:ℝ):ℂ)^j = (a:ℂ)^j * (v:ℂ)^j := by rw [ofReal_mul,mul_pow]
  rw [he]
  linear_combination (Real.sqrt (2-v):ℂ) * (a:ℂ)^j * (v:ℂ)^j * c * f a * hh

theorem positive (hk : -1 < k.re) (hw : 0 < w.re) (j : ℕ) :
    0 < (A k j w).re ∧ 0 < (B k j w).re := by
  norm_num [A,B,w₃,w₂]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem integral (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hk : -1 < k.re)
    (hw : 0 < w.re) (j : ℕ) (C : ℂ → ℂ) :
    IntegrableOn (separated f k j (C w) w) (Outer.corner L) ∧
      (∫ b in Outer.corner L, separated f k j (C w) w b) = productM f L k j C w := by
  obtain ⟨ha,hv⟩ := positive hk hw j
  let r := ra f (A k j w)
  let s := av (B k j w)
  have he : separated f k j (C w) w =ᵐ[volume.restrict (Outer.corner L)]
      fun b => C w * (r b.1 * s b.2) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with b hb using split hb.1.1 hb.2.1 f k j (C w) w
  have hr := int_ra hf.continuous hl ha
  have hv' := int_av hv
  constructor
  · apply Integrable.congr _ he.symm
    rw [Outer.corner,MeasureTheory.Measure.volume_eq_prod,← MeasureTheory.Measure.prod_restrict]
    exact (hr.mul_prod hv').const_mul _
  rw [integral_congr_ae he,integral_const_mul,Outer.corner,MeasureTheory.Measure.volume_eq_prod,
    setIntegral_prod_mul r s]
  unfold productM r s
  rw [radial_integral hf hl ha,angular_int hv,mul_comm (radialM _ _ _)]

end Cue.JetInnerFactor
