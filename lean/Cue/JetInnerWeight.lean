import Cue.JetInnerFactor

/-! The sharp angular integrability threshold after one subtraction.
The radial variable causes no loss in this half-plane. -/
noncomputable section
namespace Cue.JetInnerWeight

open Set MeasureTheory InnerFactor Cone JetInnerFactor
open scoped Topology ContDiff

variable {b : Z} {k w u : ℂ} {C M L : ℝ}

def major (C M : ℝ) (b : Z) :=
  C * (2:ℝ)^M * 2 * ‖(b.2:ℂ)^((1/2:ℂ)-1)‖

theorem integrable (C M L : ℝ) : IntegrableOn (major C M) (Outer.corner L) := by
  have h : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 L) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Ioo_subset_Icc_self
  have hv : IntegrableOn (fun x : ℝ => (x:ℂ)^((1/2:ℂ)-1)) (Ioo 0 2) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact intervalIntegral.intervalIntegrable_cpow' (by norm_num)
  rw [IntegrableOn,Outer.corner,Measure.volume_eq_prod,← Measure.prod_restrict]
  simpa only [major,one_mul] using (h.mul_prod hv.norm).const_mul (C * (2:ℝ)^M * 2)

theorem estimate (hk : -1 < k.re) (hC : 0 ≤ C)
    (h₁ : 0 ≤ (w-w₂ k).re + 1/2) (h₂ : (w-w₂ k).re + 1/2 ≤ M)
    (hx : b ∈ params) (ha : 0 < b.1) (hv : 0 < b.2) (hu : ‖u‖ ≤ C*b.2) :
    ‖IContControl.weight k w b u‖ ≤ major C M b := by
  have hA : 0 ≤ (6*k+9+2*w).re := by
    norm_num [w₂] at h₁ ⊢
    linarith
  have hB : (2*k+3/2+w).re + 1 = (w-w₂ k).re := by norm_num [w₂]; ring
  have hpow : b.2^(2*k+3/2+w).re * b.2 ≤
      (2:ℝ)^M * b.2^((1/2:ℂ)-1).re := by
    nth_rw 2 [← Real.rpow_one b.2]
    rw [← Real.rpow_add hv,hB]
    have hh := (Real.rpow_le_rpow hv.le hx.2.2 h₁).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂)
    apply (mul_le_mul_of_nonneg_right hh
      (Real.rpow_nonneg hv.le ((1/2:ℂ)-1).re)).trans' _
    rw [← Real.rpow_add hv]
    apply le_of_eq
    congr 1
    norm_num
  have he : IContControl.weight k w b u =
      (b.1:ℂ)^(6*k+9+2*w) * (b.2:ℂ)^(2*k+3/2+w) * (Real.sqrt (2-b.2):ℂ) * u := by
    rw [← scaled_weight k w b.1 b.2 ha hv,IContControl.weight,Outer.weighted,
      Real.sqrt_mul hv.le,Complex.ofReal_mul,JetInnerAngular.sqrt_eq hv.le]
    ring
  have ha' := Real.rpow_le_one ha.le (show b.1 ≤ 1 by linarith [hx.1.2]) hA
  have hs : Real.sqrt (2-b.2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  rw [he,major,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos ha,Complex.norm_cpow_eq_rpow_re_of_pos hv,
    Complex.norm_cpow_eq_rpow_re_of_pos hv]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ha' (by positivity))
    hs (Real.sqrt_nonneg _) (by positivity)) hu (norm_nonneg _) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*2 by positivity) using 1 <;> ring

end Cue.JetInnerWeight
