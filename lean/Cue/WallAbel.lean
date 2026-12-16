import Cue.WallZero
import Cue.WallMonotone
import Cue.FirstMoment

/-! # A Tauberian bound for the angular trace at s = 1
Monotonicity for negative real parameters bounds the unaveraged
moment by the Abelian limit of its Mellin integral. -/
noncomputable section
namespace Cue.WallAbel
open WallSmooth WeylAE MeasureTheory Set Filter Complex ResiduePhysical WeylCutoff Torus
open scoped Topology

variable {b y s t : ℝ}

def mass (b s : ℝ) := ∫ a in cube, ‖weight b s a‖

theorem mass_pos (b s : ℝ) : 0 ≤ mass b s := integral_nonneg (fun _ => norm_nonneg _)

theorem mass_mono (hb : b < 0) (hs : 1 < s) (hst : s ≤ t) : mass b t ≤ mass b s := by
  have hi {x : ℝ} (hx : 1 < x) : IntegrableOn (weight b x) cube := by
    have h := Physical.original_integrable (k := b) (t := -Real.log x)
      (.inr (neg_neg_of_pos (Real.log_pos hx)))
    rw [neg_neg,Real.exp_log (by linarith)] at h
    exact h
  refine integral_mono (hi (hs.trans_le hst)).norm (hi hs).norm ?_
  intro a
  simp only [weight,norm_mul,norm_cpow_eq_rpow_re_of_pos (WallMonotone.pos a hs),
    norm_cpow_eq_rpow_re_of_pos (WallMonotone.pos a (hs.trans_le hst)),ofReal_re]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (WallMonotone.pos a hs)
    (WallMonotone.mono a hs.le hst) hb.le) (norm_nonneg _)

def f (b y t : ℝ) := (t:ℂ)^((y:ℂ)-1) • physical false χ b t

theorem absolute (b y : ℝ) :
    ‖mellin (physical false χ b) y‖ = ∫ t in Ioi (0:ℝ), ‖f b y t‖ := by
  have he : mellin (physical false χ b) y = ((∫ t in Ioi (0:ℝ), ‖f b y t‖:ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change f b y t = _
    have hp : 0 < t := ht
    rw [f,smul_eq_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hp,sub_re,one_re,ofReal_re,
      ofReal_mul,ofReal_cpow hp.le,ofReal_sub,ofReal_one,← MellinPositive.positive]
  rw [he,Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

theorem lower (hb : -1 < b) (hb' : b < 0) (ht : 0 < t) (ht' : t ≤ 1/4) (hy : 0 < y) :
    t^y * (MellinPositive.c * mass b (1+t)) ≤ ‖(y:ℂ) * mellin (physical false χ b) y‖ := by
  have hi : IntegrableOn (f b y) (Ioi (0:ℝ)) := (MellinWall.full false (k := b) (w := y) hb hy).1
  have hm : IntegrableOn (fun x : ℝ => x^(y-1)) (Ioo 0 t) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith)
  have hsub : Ioo 0 t ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have h₁ : (∫ x in Ioo (0:ℝ) t, x^(y-1) * (MellinPositive.c * mass b (1+t))) ≤
      ∫ x in Ioi (0:ℝ), ‖f b y x‖ := by
    refine le_trans ?_ (setIntegral_mono_set hi.norm (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun _ h => hsub h)))
    refine integral_mono_ae (hm.mul_const _) ((hi.mono_set hsub).norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have he : χ x = 1 := by
      simp [χ,Real.smoothTransition.one_of_one_le (show 1 ≤ 2-4*x by linarith [hx.2])]
    simp only [f,smul_eq_mul,physical,Strip.physical,he,one_mul,sign,Bool.false_eq_true,if_false,
      norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,sub_re,ofReal_re,one_re,MellinPositive.positive_integral]
    rw [Complex.norm_of_nonneg (mul_nonneg MellinPositive.c_pos.le (integral_nonneg fun _ => norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mass_mono hb' (by linarith [hx.1]) (by linarith [hx.2])) MellinPositive.c_pos.le)
      (Real.rpow_nonneg hx.1.le _)
  rw [integral_mul_const,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hy.ne',sub_zero] at h₁
  rw [norm_mul,Complex.norm_of_nonneg hy.le,absolute b y]
  convert mul_le_mul_of_nonneg_left h₁ hy.le using 1
  field_simp

theorem bound (b : ℝ) (hb : -1 < b) (hb' : b < 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), (∫ a in cube, ‖weight (b:ℂ) s a‖) ≤ C := by
  refine ⟨‖WallZero.constant false b‖ / MellinPositive.c,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (1:ℝ)<5/4 by norm_num))] with s hs hs'
  have hp : 0 < s-1 := sub_pos.mpr hs
  have ht : Tendsto (fun y : ℝ => (s-1)^y) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun y : ℝ => (s-1)^y) from
      continuous_const.rpow continuous_id (fun _ => .inl hp.ne')).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  rw [le_div_iff₀ MellinPositive.c_pos,mul_comm,← one_mul (MellinPositive.c * _)]
  apply le_of_tendsto_of_tendsto (ht.mul tendsto_const_nhds) (WallZero.limit false (k := b) hb).norm
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa [mass] using lower hb hb' hp (by linarith) (show 0 < y from hy)

end Cue.WallAbel
