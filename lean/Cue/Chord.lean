import Cue.MellinTransform

/-!
# The chord integral on the pair face

We first use the Cayley parameter γ = 2 arctan(3a) of the cone chart,
then y = 9a² and the Mellin integral on the positive half-line.
This proves the uncut normalization in Section 4.3.
-/

noncomputable section
namespace Cue.Chord

open Complex MeasureTheory Set Cone Mellin
open scoped Real

def chordPower (k : ℂ) (x : ℝ) : ℂ :=
  (‖1 - exp (I * (x : ℂ))‖ : ℂ) ^ (2*k+4)

theorem continuous_power {k : ℂ} (hk : -1 < k.re) : Continuous (chordPower k) := by
  have hp : 0 < (2*k+4).re := by norm_num; linarith
  exact (continuous_ofReal_cpow_const hp).comp
    (show Continuous (fun x : ℝ => ‖1 - exp (I * (x : ℂ))‖) by fun_prop)

theorem power_even (k : ℂ) (x : ℝ) : chordPower k (-x) = chordPower k x := by
  unfold chordPower
  rw [norm_sub_rev, norm_exp_I_mul_ofReal_sub_one, neg_div, Real.sin_neg, mul_neg, norm_neg,
    norm_sub_rev 1, norm_exp_I_mul_ofReal_sub_one]

private theorem angle_image : γ '' Ioi 0 = Ioo 0 π := by
  ext t
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hp : 0 < a := ha
    unfold γ
    exact ⟨mul_pos (by norm_num) (Real.arctan_pos.mpr (by positivity)),
      by linarith [Real.arctan_lt_pi_div_two (3*a)]⟩
  · intro ht
    have hl : 0 < t/2 := half_pos ht.1
    have hr : t/2 < π/2 := by linarith [ht.2]
    refine ⟨Real.tan (t/2)/3,
      div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hl hr) (by norm_num), ?_⟩
    rw [γ, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0),
      Real.arctan_tan (by linarith [Real.pi_pos]) hr]
    ring

private theorem angle_inj : InjOn γ (Ioi 0) := by
  intro x _ y _ h
  exact mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0)
    (Real.arctan_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h))

def coneDensity (k : ℂ) (a : ℝ) :=
  12 * (6 : ℂ) ^ (2*k+4) * (a : ℂ) ^ (2*k+4) * ((1+9*a^2 : ℝ) : ℂ) ^ (-k-3)

/-- Both half intervals, with the Jacobian and the factor two from reflection. -/
theorem cayley_cutoff {k : ℂ} (hk : -1 < k.re) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hev : ∀ t, χ (-t) = χ t) :
    (∫ t : ℝ in -π..π, χ t * chordPower k t) =
      ∫ a in Ioi 0, χ (γ a) * coneDensity k a := by
  have hc : Continuous (fun t => χ t * chordPower k t) := hχ.mul (continuous_power hk)
  have he : (∫ t : ℝ in -π..0, χ t * chordPower k t) =
      ∫ t : ℝ in 0..π, χ t * chordPower k t := by
    simpa only [neg_zero, power_even, hev] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun t => χ t * chordPower k t)).symm
  have hd : ∀ a ∈ Ioi (0 : ℝ), HasDerivWithinAt γ (deriv γ a) (Ioi 0) a := by
    intro a _
    rw [(angle_derivative a).deriv]
    exact (angle_derivative a).hasDerivWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), he, ← two_mul,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← angle_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd angle_inj,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  have hp : 0 < deriv γ a := by rw [(angle_derivative a).deriv]; positivity
  rw [abs_of_pos hp, real_smul, ← mul_assoc]
  rw [mul_left_comm]
  exact congrArg (χ (γ a) * ·) (angular_weight k a ha)

theorem cayley {k : ℂ} (hk : -1 < k.re) :
    (∫ t : ℝ in -π..π, chordPower k t) = ∫ a in Ioi 0, coneDensity k a := by
  simpa only [one_mul] using cayley_cutoff hk (χ := fun _ => 1) continuous_const (fun _ => rfl)

private theorem square_image : (fun a : ℝ => 9*a^2) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    change 0 < 9*a^2
    have : 0 < a := ha
    positivity
  · intro hy
    have h : 0 < y := hy
    refine ⟨Real.sqrt y / 3, div_pos (Real.sqrt_pos.mpr h) (by norm_num), ?_⟩
    dsimp only
    rw [div_pow, Real.sq_sqrt h.le]
    ring

private theorem square_inj : InjOn (fun a : ℝ => 9*a^2) (Ioi 0) := by
  intro a ha b hb h
  have he := mul_left_cancel₀ (by norm_num : (9 : ℝ) ≠ 0) h
  have h₁ : 0 < a := ha
  have h₂ : 0 < b := hb
  nlinarith

private theorem square_deriv : ∀ a ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ => 9*x^2) ((fun x => 18*x) a) (Ioi 0) a := by
  intro a _
  have h := ((hasDerivAt_id' a).fun_pow 2).const_mul 9
  exact (h.congr_deriv (by norm_num; ring)).hasDerivWithinAt

private theorem square_power (k : ℂ) {a : ℝ} (ha : 0 < a) :
    ((9*a^2 : ℝ) : ℂ) ^ (k + 5/2 - 1) = ((3*a : ℝ) : ℂ) ^ (2*k+3) := by
  rw [show 9*a^2 = (3*a) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
    ← cpow_mul_ofReal_nonneg (by positivity)]
  push_cast
  congr 1
  ring

private theorem substitute (k : ℂ) {a : ℝ} (ha : 0 < a) :
    (2 : ℂ) ^ (2*k+5) * (|18*a| •
      (((9*a^2 : ℝ) : ℂ) ^ (k + 5/2 - 1) * (1 + ((9*a^2 : ℝ) : ℂ)) ^ (-k-3))) =
      coneDensity k a := by
  have h₁ : (2 : ℂ) ^ (2*k+5) = (2 : ℂ) ^ (2*k+4) * 2 := by
    rw [show 2*k+5 = 2*k+4+1 by ring, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
  have h₂ : (6 : ℂ) ^ (2*k+4) * (a : ℂ) ^ (2*k+4) =
      (2 : ℂ) ^ (2*k+4) * (((3*a : ℝ) : ℂ) ^ (2*k+3) * ((3*a : ℝ) : ℂ)) := by
    have hn : ((3*a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have h₃ : ((3*a : ℝ) : ℂ) ^ (2*k+4) =
        ((3*a : ℝ) : ℂ) ^ (2*k+3) * ((3*a : ℝ) : ℂ) := by
      rw [show 2*k+4 = 2*k+3+1 by ring, cpow_add _ _ hn, cpow_one]
    rw [← h₃]
    have h₄ := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 6 by norm_num) ha.le (2*k+4)
    have h₅ := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (show 0 ≤ 3*a by positivity) (2*k+4)
    rw [ofReal_ofNat] at h₄ h₅
    rw [← h₄, ← h₅]
    congr 1
    push_cast
    ring
  rw [abs_of_pos (by positivity : 0 < 18*a), real_smul, square_power k ha, h₁,
    coneDensity, mul_assoc (12 : ℂ), h₂, ofReal_add, ofReal_one]
  push_cast
  ring

/-- After squaring the Cayley parameter, the integral is precisely
the positive Mellin model at w = k+5/2 and n = -k-3. -/
theorem cone_beta {k : ℂ} (hk : -1 < k.re) :
    (∫ a in Ioi 0, coneDensity k a) =
      (2 : ℂ) ^ (2*k+5) * beta Gamma (k+5/2) (1/2) := by
  have hw : 0 < (k+5/2).re := by norm_num; linarith
  have ht : (k+5/2).re < -(-k-3).re := by norm_num; linarith
  have hp := (plus_integral hw ht).2
  rw [show -(k+5/2) - (-k-3) = 1/2 by ring] at hp
  rw [beta_eq_integral hw (by norm_num), ← hp]
  conv_rhs => rw [← square_image, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi square_deriv square_inj, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun a ha => (substitute k ha).symm

/-- The last angular integral in the absolute normalization of (4.5). -/
theorem integral {k : ℂ} (hk : -1 < k.re) :
    (∫ t : ℝ in -π..π, (‖1 - exp (I * (t : ℂ))‖ : ℂ) ^ (2*k+4)) =
      (2 : ℂ) ^ (2*k+5) * beta Gamma (k+5/2) (1/2) :=
  (cayley hk).trans (cone_beta hk)

/-- At the level of integrals the complement on the pair charts and the
localized cone term have no residual dependence on the even cutoff. -/
theorem recombine {k : ℂ} (hk : -1 < k.re) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hev : ∀ t, χ (-t) = χ t) :
    (∫ t : ℝ in -π..π, (1 - χ t) * chordPower k t) +
      (∫ a in Ioi 0, χ (γ a) * coneDensity k a) =
      (2 : ℂ) ^ (2*k+5) * beta Gamma (k+5/2) (1/2) := by
  have h₁ : Continuous (fun t => (1 - χ t) * chordPower k t) :=
    (continuous_const.sub hχ).mul (continuous_power hk)
  have h₂ : Continuous (fun t => χ t * chordPower k t) := hχ.mul (continuous_power hk)
  rw [← cayley_cutoff hk hχ hev, ← intervalIntegral.integral_add
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  simp only [sub_mul, one_mul, sub_add_cancel]
  exact integral hk

end Cue.Chord
