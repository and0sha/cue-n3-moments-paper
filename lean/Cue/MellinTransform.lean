import Cue.MellinGamma

/-!
# The two Mellin integrals on the positive real axis

We prove absolute convergence and evaluate the integrals before any
change of variable. The common substitution is y = 1/x - t on (0,1).
For t = 1 this is the reflected beta substitution on the whole plus
integral. For t = 0 it gives the tail of the minus integral. In the
minus case we may discard the single point y = 1.
-/

noncomputable section
namespace Cue.Mellin
open Complex MeasureTheory Set

private theorem beta_on_unit {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
      (Ioo 0 1) ∧
    (∫ x : ℝ in Ioo 0 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) =
      betaIntegral u v := by
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hu hv)
  · rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private theorem tail_image (t : ℝ) :
    (fun x : ℝ => x⁻¹ - t) '' Ioo 0 1 = Ioi (1 - t) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sub_lt_sub_right ((one_lt_inv₀ hx.1).mpr hx.2) t
  · intro hy
    have hy' : 1 < y + t := (sub_lt_iff_lt_add).mp hy
    exact ⟨(y + t)⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy'), inv_lt_one_of_one_lt₀ hy'⟩,
      by simp⟩

private theorem tail_change (t : ℝ) (g : ℝ → ℂ) {u v : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, (x⁻¹ ^ 2 : ℝ) • g (x⁻¹ - t) =
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) :
    IntegrableOn g (Ioi (1 - t)) ∧
      (∫ y in Ioi (1 - t), g y) = betaIntegral u v := by
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun z => z⁻¹ - t)
      ((fun z : ℝ => -1 / z ^ 2) x) (Ioo 0 1) x := by
    intro x hx
    exact (((hasDerivAt_id' x).fun_inv hx.1.ne').sub_const t).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹ - t) (Ioo 0 1) := by
    intro x _ y _ hxy
    simpa using hxy
  have heq : EqOn (fun x : ℝ => |-1 / x ^ 2| • g (x⁻¹ - t))
      (fun x => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) (Ioo 0 1) := by
    intro x hx
    simpa [abs_div, abs_of_nonneg (sq_nonneg x), inv_pow] using h x hx
  rw [← tail_image t, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hder hinj, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hder hinj, integrableOn_congr_fun heq measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq]
  exact beta_on_unit hu hv

private theorem tail_weight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b : ℂ) :
    (x⁻¹ ^ 2 : ℝ) • ((((x⁻¹ - 1 : ℝ) : ℂ)) ^ a * ((x⁻¹ : ℝ) : ℂ) ^ b) =
      (x : ℂ) ^ (-2 - a - b) * (1 - (x : ℂ)) ^ a := by
  have h₀ : x ≠ 0 := hx.1.ne'
  have h₁ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₀
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx.1.le]
    exact Real.pi_ne_zero.symm
  rw [real_smul, show x⁻¹ - 1 = (1 - x) * x⁻¹ by field_simp,
    ofReal_mul, mul_cpow_ofReal_nonneg (sub_nonneg.mpr hx.2.le)
      (inv_nonneg.mpr hx.1.le), ofReal_sub, ofReal_one, ofReal_pow, ofReal_inv,
    inv_cpow _ _ harg, inv_cpow _ _ harg, cpow_sub _ _ h₁, cpow_sub _ _ h₁,
    cpow_neg, cpow_ofNat, inv_pow]
  ring

/-- Mellin transform of a shifted power. No lower bound on Re n is
needed on the plus side, a fact also used for the transverse integral. -/
theorem plus_integral {w n : ℂ} (hw : 0 < w.re) (ht : w.re < -n.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * (1 + (y : ℂ)) ^ n) (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (w - 1) * (1 + (y : ℂ)) ^ n) =
      betaIntegral w (-w - n) := by
  have hq : 0 < (-w - n).re := by simp only [sub_re, neg_re]; linarith
  rw [betaIntegral_symm (-w - n) w, ← sub_self (1 : ℝ)]
  apply tail_change 1 _ hq hw
  intro x hx
  rw [show 1 + ((x⁻¹ - 1 : ℝ) : ℂ) = ((x⁻¹ : ℝ) : ℂ) by push_cast; ring,
    tail_weight hx, show -2 - (w - 1) - n = -w - n - 1 by ring]

private theorem minus_head {w n : ℂ} (hw : 0 < w.re) (hn : 0 < (n + 1).re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n)
      (Ioc 0 1) ∧
    (∫ y : ℝ in Ioc 0 1, (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n) =
      betaIntegral w (n + 1) := by
  have heq : EqOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n)
      (fun y => (y : ℂ) ^ (w - 1) * (1 - (y : ℂ)) ^ (n + 1 - 1)) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [abs_of_pos (sub_pos.mpr hx.2), ofReal_sub, ofReal_one, add_sub_cancel_right]
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, integral_Ioc_eq_integral_Ioo,
    integrableOn_congr_fun heq measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo heq]
  exact beta_on_unit hw hn

private theorem minus_tail {w n : ℂ} (ht : w.re < -n.re) (hn : 0 < (n + 1).re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n)
      (Ioi 1) ∧
    (∫ y : ℝ in Ioi 1, (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n) =
      betaIntegral (-w - n) (n + 1) := by
  have hq : 0 < (-w - n).re := by simp only [sub_re, neg_re]; linarith
  have h := tail_change 0
    (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n) hq hn
  simp only [sub_zero] at h
  apply h
  intro x hx
  rw [abs_of_neg (sub_neg.mpr ((one_lt_inv₀ hx.1).mpr hx.2)), neg_sub,
    mul_comm, tail_weight hx, show -2 - n - (w - 1) = -w - n - 1 by ring,
    add_sub_cancel_right]

/-- Split at the singularity y = 1. The hypotheses ensure both local
integrability at the singularity and convergence at the origin and infinity. -/
theorem minus_integral {w n : ℂ} (hw : 0 < w.re) (ht : w.re < -n.re)
    (hn : 0 < (n + 1).re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n)
      (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ n) =
      betaIntegral w (n + 1) + betaIntegral (-w - n) (n + 1) := by
  obtain ⟨hi, hi'⟩ := minus_head hw hn
  obtain ⟨hj, hj'⟩ := minus_tail ht hn
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union hd measurableSet_Ioi hi hj, hi', hj']
  exact ⟨hi.union hj, rfl⟩

/-- In the common strip both original Mellin integrals are absolutely
convergent and agree with the two meromorphic functions of
`split_meromorphic`. No integral at a continued pole is used here. -/
theorem mellin_models {k w : ℂ} (hk : -1 < k.re) (hw : 0 < w.re)
    (ht : w.re < -2 * k.re - 1) :
    (IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 + y| : ℝ) : ℂ) ^ (2 * k + 1))
      (Ioi 0) ∧
      (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (w - 1) * ((|1 + y| : ℝ) : ℂ) ^ (2 * k + 1)) =
        Jplus Gamma w (p k)) ∧
    (IntegrableOn (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ (2 * k + 1))
      (Ioi 0) ∧
      (∫ y : ℝ in Ioi 0, (y : ℂ) ^ (w - 1) * ((|1 - y| : ℝ) : ℂ) ^ (2 * k + 1)) =
        Jminus Gamma w (p k)) := by
  have ht' : w.re < -(2 * k + 1).re := by norm_num; linarith
  have hn : 0 < (2 * k + 1 + 1).re := by norm_num; linarith
  have hb := split_original hk hw ht
  rw [hb.1, hb.2, show 1 - w - p k = -w - (2 * k + 1) by unfold p; ring,
    show p k = 2 * k + 1 + 1 by unfold p; ring]
  refine ⟨?_, minus_integral hw ht' hn⟩
  have heq : EqOn
      (fun y : ℝ => (y : ℂ) ^ (w - 1) * ((|1 + y| : ℝ) : ℂ) ^ (2 * k + 1))
      (fun y : ℝ => (y : ℂ) ^ (w - 1) * (1 + (y : ℂ)) ^ (2 * k + 1)) (Ioi 0) := by
    intro y hy
    dsimp only
    rw [abs_of_pos (add_pos zero_lt_one (show (0 : ℝ) < y from hy)), ofReal_add, ofReal_one]
  rw [integrableOn_congr_fun heq measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi heq]
  exact plus_integral hw ht'

end Cue.Mellin
