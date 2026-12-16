import Cue.PositiveGerm
import Cue.WallBoundary

/-! # Uniform control at the exterior parameter k = -1
A small loss in radial weight moves the wall estimate across -1.
The bound is only used on the exterior, where there are no zeros. -/
noncomputable section
namespace Cue.LimitWall
open WeylAE Torus MeasureTheory Set Filter EdgeWeak EdgeSeq ResiduePhysical
open scoped Topology

def x (s : ℝ) := t (sign false) s
def b : ℝ := -31/32

variable {k : ℂ} {s : ℝ}

theorem lower (hs : s ∈ I false) (a : ZeroLocus.Angles) : (x s/3)^4 ≤ B s a := by
  have h := WallMonotone.lower a le_rfl (FirstMoment.exterior hs).le
  rw [Real.sqrt_one] at h
  have hp : 0 < x s := (inside hs).1
  have hu : x s < 1 := (inside hs).2
  have hx : x s = s-1 := by simp [x,t,sign]
  have hd : (x s/3) ≤ Real.sqrt s - 1 := by
    have hr : 1 + x s/3 ≤ Real.sqrt s := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  have hb : 0 ≤ B 1 a := sq_nonneg _
  exact (pow_le_pow_left₀ (by positivity) hd 4).trans (by linarith [show 0 ≤ (Real.sqrt s - 1)^4 by positivity])

theorem norm (hs : s ∈ I false) (hl : -33/32 < k.re) (hu : k.re < b) (a : ZeroLocus.Angles) :
    ‖WallSmooth.weight k s a‖ ≤ (x s/3)^(-(1/4):ℝ) * ‖WallSmooth.weight b 1 a‖ := by
  have hp : 0 < x s := (inside hs).1
  have hx : 0 < x s/3 := by positivity
  have hx' : x s/3 ≤ 1 := by linarith [show x s < 1 from (inside hs).2]
  have hB := (pow_pos hx 4).trans_le (lower hs a)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (WallTrace.monotone_norm (FirstMoment.exterior hs).le (show b ≤ 0 by norm_num [b]) a)
    (Real.rpow_nonneg hx.le (-(1/4))))
  simp only [WallSmooth.weight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hB,
    Complex.ofReal_re,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show k.re = k.re-b+b by ring,Real.rpow_add hB]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
  apply (Real.rpow_le_rpow_of_nonpos (pow_pos hx 4) (lower hs a) (by linarith : k.re-b ≤ 0)).trans
  rw [← Real.rpow_natCast_mul hx.le]
  apply Real.rpow_le_rpow_of_exponent_ge hx hx'
  norm_num [b]
  linarith

def mass := ‖WallSmooth.normFactor‖ *
  ∫ a in cube, ‖WallSmooth.weight (b:ℂ) 1 a‖

theorem nonneg : 0 ≤ mass :=
  mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem exterior (hs : s ∈ I false) (hl : -33/32 < k.re) (hu : k.re < b) :
    ‖Physical.original k s‖ ≤ mass * (x s/3)^(-(1/4):ℝ) := by
  change ‖WallSmooth.normFactor * ∫ a in cube, WallSmooth.weight k s a‖ ≤ _
  rw [norm_mul,mass,mul_assoc,mul_comm (∫ a in cube, _),← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono (FirstMoment.angular k hs).norm
    ((WallBoundary.integrable (k := (b:ℂ)) (by norm_num [b])).norm.const_mul _) (norm hs hl hu)

theorem major : IntegrableOn (fun s => (x s/3)^(-(1/4):ℝ) * x s^(-(5/8):ℝ)) (I false) := by
  have hi : IntegrableOn (fun t => t ^ (-(7/8):ℝ)) (Ioo 0 (3/4:ℝ)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by norm_num)
  have hh := (integrable_indicator_iff measurableSet_Ioo).mpr hi |>.comp_add_left (-1)
  apply ((hh.div_const ((3:ℝ)^(-(1/4):ℝ))).integrableOn (s := I false)).congr
  filter_upwards [ae false] with s hs
  have hp : 0 < x s := (inside hs).1
  have hx : x s = -1+s := by simp [x,t,sign];ring
  have hm : -1+s ∈ Ioo (0:ℝ) (3/4) := by
    norm_num [I,l,r,endpt,sign] at hs ⊢
    constructor <;> linarith
  rw [indicator_of_mem hm,← hx,Real.div_rpow hp.le (by norm_num),div_mul_eq_mul_div,
    ← Real.rpow_add hp]
  norm_num

end Cue.LimitWall
