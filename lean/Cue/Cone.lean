import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Endpoint calculations in the Mellin proof of Proposition 4.4

The statements here concern the exponents, separation of possible poles, and
pointwise factors in the local models. No analytic continuation or exchange
of limits and integrals is assumed in these calculations.
-/

noncomputable section

namespace Cue.Cone

/-- Excluding the two lattices in Proposition 4.4. -/
def Nonresonant (k : ℂ) : Prop :=
  (∀ n : ℤ, 4 * k ≠ (n : ℂ)) ∧ (∀ n : ℤ, 3 * k ≠ (n : ℂ))

def w₄ (k : ℂ) := -4 * k - 9
def w₃ (k : ℂ) := -3 * k - 5
def w₂ (k : ℂ) := -2 * k - 5 / 2
def d (w k : ℂ) := w + 2 * k + 1

/-- Regular radial, scaled radial and angular exponents, including
the powers of the Weyl measure. -/
def radial (w k : ℂ) := 4 * k + 8 + w
def scaled (w k : ℂ) := radial w k + d w k
def angular (w k : ℂ) := 1 / 2 + d w k

theorem endpoint_denominators (w k : ℂ) :
    radial w k + 1 = w - w₄ k ∧
    scaled w k + 1 = 2 * (w - w₃ k) ∧
    angular w k + 1 = w - w₂ k := by
  unfold scaled radial angular d w₄ w₃ w₂
  constructor
  · ring
  constructor <;> ring

/-- Cancellation of the simple pole factors, including the factor 1/2. -/
theorem pole_coefficients (w k : ℂ) (h₃ : w ≠ w₃ k) (h₂ : w ≠ w₂ k) :
    (w - w₃ k) / (scaled w k + 1) = 1 / 2 ∧
    (w - w₂ k) / (angular w k + 1) = 1 := by
  obtain ⟨_, e₃, e₂⟩ := endpoint_denominators w k
  rw [e₃, e₂]
  constructor
  · have ht := sub_ne_zero.mpr h₃
    field_simp
  · exact div_self (sub_ne_zero.mpr h₂)

theorem face_exponents (k : ℂ) :
    angular (w₃ k) k = -k - 7 / 2 ∧
    scaled (w₂ k) k = 2 * k + 4 ∧
    d (w₄ k) k = -2 * k - 8 ∧
    d (w₃ k) k = -k - 4 ∧
    d (w₂ k) k = -3 / 2 := by
  unfold scaled radial angular d w₄ w₃ w₂
  repeat' constructor
  all_goals ring

/-- The angular integral at w₃ does not satisfy the ordinary power
integrability test in the physical strip, while the radial one at w₂ does. -/
theorem face_real_parts (k : ℂ) (hk : -1 < k.re) :
    (angular (w₃ k) k).re < -1 ∧ -1 < (scaled (w₂ k) k).re := by
  obtain ⟨h, h', _⟩ := face_exponents k
  rw [h, h']
  norm_num
  constructor <;> linarith

/-- No leading exponent collides with a Taylor pole. -/
theorem avoid_taylor {k : ℂ} (h : Nonresonant k) (n : ℤ) :
    w₄ k ≠ (n : ℂ) ∧ w₃ k ≠ (n : ℂ) ∧ w₂ k ≠ (n : ℂ) := by
  unfold w₄ w₃ w₂
  refine ⟨fun e => h.1 (-n - 9) ?_, fun e => h.2 (-n - 5) ?_,
    fun e => h.1 (-2 * n - 5) ?_⟩
  · push_cast
    linear_combination -e
  · push_cast
    linear_combination -e
  · push_cast
    linear_combination -2 * e

/-- None of the three radial homogeneities is integral. -/
theorem avoid_radial {k : ℂ} (h : Nonresonant k) (n : ℤ) :
    d (w₄ k) k ≠ (n : ℂ) ∧ d (w₃ k) k ≠ (n : ℂ) ∧
    d (w₂ k) k ≠ (n : ℂ) := by
  obtain ⟨_, _, h₄, h₃, h₂⟩ := face_exponents k
  rw [h₄, h₃, h₂]
  refine ⟨fun e => h.1 (-2 * n - 16) ?_, fun e => h.1 (-4 * n - 16) ?_, ?_⟩
  · push_cast
    linear_combination -2 * e
  · push_cast
    linear_combination -4 * e
  · intro e
    have et : -3 = 2 * (n : ℂ) := by linear_combination 2 * e
    have en : (-3 : ℤ) = 2 * n := by exact_mod_cast et
    omega

/-- Differences avoid all relevant lattices, including half-integer
translates from the scaled radial face. Signed shifts cover both directions. -/
theorem avoid_translates {k : ℂ} (h : Nonresonant k) (n : ℤ) :
    w₄ k - w₃ k ≠ (n : ℂ) / 2 ∧ w₂ k - w₃ k ≠ (n : ℂ) / 2 ∧
    w₄ k - w₂ k ≠ (n : ℂ) := by
  unfold w₄ w₃ w₂
  refine ⟨fun e => h.1 (-2 * n - 16) ?_, fun e => h.1 (2 * n - 10) ?_,
    fun e => h.1 (-2 * n - 13) ?_⟩
  · push_cast
    linear_combination -4 * e
  · push_cast
    linear_combination 4 * e
  · push_cast
    linear_combination -2 * e

/-- The denominators obtained by angular Taylor subtraction at w₃ are nonzero. -/
theorem angular_counterterm_ne_zero {k : ℂ} (h : Nonresonant k) (j : ℕ) :
    (j : ℂ) - k - 5 / 2 ≠ 0 := by
  intro e
  apply h.1 (4 * (j : ℤ) - 10)
  push_cast
  linear_combination -4 * e

/-- The factors as written on the pair and triple charts. The real square
roots and positive real powers fix the branch unambiguously. -/
def K : ℂ :=
  3 * 4 * (((2 / 3 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (6 * (2 * (Real.pi : ℂ)) ^ 3)

def D (k : ℂ) : ℂ :=
  (2 : ℂ) ^ (9 + 4 * k) * 9 * (Real.sqrt 3 : ℂ) / (Real.pi : ℂ) ^ 3

private theorem sqrt_relation :
    Real.sqrt 3 * Real.sqrt 2 = (9 / 2 : ℝ) * (2 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
  have h : Real.sqrt (2 / 3) * Real.sqrt 3 = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  rw [← h, Real.rpow_div_two_eq_sqrt _ (by norm_num : (0 : ℝ) ≤ 2/3)]
  have h₃ : Real.sqrt (2 / 3) ^ (3 : ℝ) = Real.sqrt (2 / 3) ^ (3 : ℕ) := by
    simp
  rw [h₃]
  have a := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  linear_combination Real.sqrt (2/3) * a - (9 / 2) * Real.sqrt (2/3) * b

private theorem scale_four (k : ℂ) :
    (4 : ℂ) ^ w₂ k * (2 : ℂ) ^ (9 + 4 * k) = 16 := by
  have h : (2 : ℂ) ^ (2 * w₂ k) = (4 : ℂ) ^ w₂ k := by
    convert Complex.natCast_cpow_natCast_mul 2 2 (w₂ k) using 1
    norm_num
  rw [← h, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    show 2 * w₂ k + (9 + 4 * k) = (4 : ℂ) by unfold w₂; ring,
    Complex.cpow_ofNat]
  norm_num

/-- Exact equality of the normalization constants after the change
of variable 3a = tan(|γ|/2). It is valid for every complex k. -/
theorem match_constants (k : ℂ) :
    (4 : ℂ) ^ w₂ k * D k * (Real.sqrt 2 : ℂ) * (6 : ℂ) ^ (2 * k + 1) =
      12 * K * (6 : ℂ) ^ (2 * k + 4) := by
  have h₆ : (6 : ℂ) ^ (2 * k + 4) = (6 : ℂ) ^ (2 * k + 1) * 216 := by
    rw [show 2*k + 4 = 2*k + 1 + 3 by ring, Complex.cpow_add _ _ (by norm_num : (6 : ℂ) ≠ 0),
      Complex.cpow_ofNat]
    norm_num
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) =
      (9 / 2 : ℂ) * (((2 / 3 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sqrt_relation, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  unfold D K
  rw [h₆]
  calc
    _ = ((4 : ℂ) ^ w₂ k * (2 : ℂ) ^ (9 + 4 * k)) * 9 *
        ((Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ)) * (6 : ℂ) ^ (2*k+1) / (Real.pi : ℂ)^3 := by ring
    _ = _ := by
      rw [scale_four, hs]
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
      ring

/-- Pointwise recombination of the cone and the pair amplitudes with an
arbitrary cutoff value. The remaining common angular weight is denoted by f. -/
theorem cancel_cutoff (k χ H f : ℂ) :
    (4 : ℂ) ^ w₂ k * D k * (Real.sqrt 2 : ℂ) * (6 : ℂ) ^ (2 * k + 1) *
        H * (χ * f) + 12 * K * (6 : ℂ) ^ (2 * k + 4) * H * ((1 - χ) * f) =
      12 * K * (6 : ℂ) ^ (2 * k + 4) * H * f := by
  rw [match_constants]
  ring

/-- Positive-half interval angular coordinate. -/
def γ (a : ℝ) := 2 * Real.arctan (3 * a)

theorem angle_derivative (a : ℝ) :
    HasDerivAt γ (6 / (1 + 9 * a ^ 2)) a := by
  have ha : HasDerivAt (fun x : ℝ => 3 * x) 3 a := hasDerivAt_const_mul _
  have hg := ((Real.hasDerivAt_arctan (3 * a)).comp a ha).const_mul 2
  apply hg.congr_deriv
  rw [show (3 * a)^2 = 9 * a^2 by ring]
  ring

theorem chord (a : ℝ) (ha : 0 ≤ a) :
    ‖1 - Complex.exp (Complex.I * (γ a : ℂ))‖ = 6*a / Real.sqrt (1+9*a^2) := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show γ a / 2 = Real.arctan (3*a) by unfold γ; ring,
      abs_of_nonneg (mul_nonneg (by norm_num)
        (Real.sin_arctan_nonneg.mpr (mul_nonneg (by norm_num) ha))),
      Real.sin_arctan, show (3 * a)^2 = 9 * a^2 by ring]
  ring

/-- Complex power form of the angular weight after changing variables.
This avoids branch ambiguities by working only with positive real bases. -/
theorem angular_weight (k : ℂ) (a : ℝ) (ha : 0 < a) :
    (2 : ℂ) * ((deriv γ a : ℝ) : ℂ) *
        (‖1 - Complex.exp (Complex.I * (γ a : ℂ))‖ : ℂ) ^ (2*k+4) =
      12 * (6 : ℂ) ^ (2*k+4) * (a : ℂ) ^ (2*k+4) *
        ((1+9*a^2 : ℝ) : ℂ) ^ (-k-3) := by
  rw [(angle_derivative a).deriv, chord a ha.le]
  let x := 1 + 9*a^2
  have hx : 0 < x := by unfold x; positivity
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs : ((Real.sqrt x : ℝ) : ℂ) ^ (2*k+4) = (x : ℂ) ^ (k+2) := by
    rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hx.le]
    push_cast
    congr 1
    ring
  have hd : ((x : ℂ) ^ (k+2)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
  have hq : ((6*a / Real.sqrt x : ℝ) : ℂ) ^ (2*k+4) =
      (6 : ℂ) ^ (2*k+4) * (a : ℂ) ^ (2*k+4) / (x : ℂ) ^ (k+2) := by
    rw [eq_div_iff hd, ← hs, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      ← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) ha.le, Complex.ofReal_ofNat]
  rw [hq, Complex.ofReal_div, Complex.ofReal_ofNat,
      show -k-3 = -(k+2+1) by ring, Complex.cpow_neg, Complex.cpow_add (k+2) 1 hn,
      Complex.cpow_one, mul_inv_rev]
  dsimp [x]
  ring

/-- The normalized cubic trace factor E(T,v) of the cone. -/
def E (T v : ℝ) := 1 - T + 2 / (3 * Real.sqrt 3) * T ^ (3 / 2 : ℝ) * (1 - v)

theorem cone_value (v : ℝ) : E 3 v = -2 * v := by
  unfold E
  rw [Real.rpow_div_two_eq_sqrt _ (by norm_num : (0 : ℝ) ≤ 3),
      show Real.sqrt 3 ^ (3 : ℝ) = Real.sqrt 3 ^ (3 : ℕ) by simp,
      pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne'
  field_simp
  ring

theorem cone_derivative (v : ℝ) : HasDerivAt (fun t => E t v) (-v) 3 := by
  have h := Real.hasDerivAt_rpow_const (p := 3/2) (x := 3) (Or.inl (by norm_num))
  have e := ((hasDerivAt_id' (3:ℝ)).const_sub 1).add
    ((h.const_mul (2 / (3 * Real.sqrt 3))).mul_const (1 - v))
  apply e.congr_deriv
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne'
  field_simp
  ring

/-- Squared modulus of the limiting derivative on the innermost
triple chart. -/
def tripleSq (σ x y z : ℝ) :=
  (3 - (x*y+y*z+z*x))^2 + (2*σ*(x+y+z))^2

theorem triple_chart (σ x y z : ℝ) (hσ : σ ^ 2 = 1) :
    tripleSq σ x y z = tripleSq 1 x y z ∧ 0 < tripleSq σ x y z := by
  have he : tripleSq σ x y z = tripleSq 1 x y z := by
    unfold tripleSq
    linear_combination 4 * (x+y+z)^2 * hσ
  refine ⟨he, ?_⟩
  rw [he]
  unfold tripleSq
  by_cases h : x + y + z = 0
  · have hq : 0 < 3 - (x*y+y*z+z*x) := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, congrArg (fun t : ℝ => t^2) h]
    exact add_pos_of_pos_of_nonneg (pow_pos hq _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) h))

/-- The only interior zero of the limiting scaled model occurs on
the minus side. The shear does not change the absolute determinant. -/
theorem inner_zero (σ a v y t : ℝ) (hσ : σ = 1 ∨ σ = -1) (hy : 0 ≤ y) :
    (t = 0 ∧ -6*(σ*y+1)-3*a*v*t = 0 ↔ σ = -1 ∧ y = 1 ∧ t = 0) ∧
    |0 * (-3*a*v) - 1 * (-6*σ)| = 6 := by
  rcases hσ with rfl | rfl
  · norm_num
    intro h
    rw [h]
    linarith
  · norm_num
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨by linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

/-- Pointwise Mellin factorization after the substitution q = a v.
Positive bases are essential to the power-of-product rule used here. -/
theorem scaled_weight (k w : ℂ) (a v : ℝ) (ha : 0 < a) (hv : 0 < v) :
    (a : ℂ) ^ radial w k * (v : ℂ) ^ (1/2 : ℂ) * ((a*v : ℝ) : ℂ) ^ d w k =
      (a : ℂ) ^ (6*k+9+2*w) * (v : ℂ) ^ (2*k+3/2+w) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hv.le,
      show 6*k+9+2*w = radial w k + d w k by unfold radial d; ring,
      show 2*k+3/2+w = 1/2 + d w k by unfold d; ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
  ring

/-- Angular density times both halves of the angular Jacobian. -/
def pairMass (k : ℂ) (a : ℝ) : ℂ :=
  2 * ((deriv γ a : ℝ) : ℂ) * (‖1 - Complex.exp (Complex.I * (γ a : ℂ))‖ : ℂ) ^ (2*k+4)

/-- Exact pointwise recombination at w₂ of the two chart contributions.
Here H = H_{σ,1}(w₂,k), and χ is the value of the cutoff at 3a.
Integration and the identification of the local residues are separate steps. -/
theorem recombine (k χ H : ℂ) (a : ℝ) (ha : 0 < a) :
    (4 : ℂ) ^ w₂ k * D k * (Real.sqrt 2 : ℂ) * (6 : ℂ) ^ (2 * k + 1) *
        H * ((a : ℂ) ^ (2*k+4) * χ * ((1+9*a^2 : ℝ) : ℂ) ^ (-k-3)) +
      K * H * ((1-χ) * pairMass k a) =
      K * H * pairMass k a := by
  unfold pairMass
  rw [angular_weight k a ha, match_constants]
  ring

open Filter Topology

/-- Limit characterization of the coefficient of a possible simple pole.
The name does not imply that the function is already known to be meromorphic. -/
def PoleLimit (F : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun w => (w - a) * F w) (𝓝[≠] a) (𝓝 c)

private theorem basic_limit (a c : ℂ) (f g : ℂ → ℂ) (hc : c ≠ 0)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    PoleLimit (fun w => f w / (c * (w - a)) + g w) a (f a / c) := by
  have ht : ContinuousAt (fun w => f w / c + (w - a) * g w) a :=
    (hf.div_const c).add ((continuousAt_id.sub continuousAt_const).mul hg)
  have hl : Tendsto (fun w => f w / c + (w - a) * g w) (𝓝[≠] a) (𝓝 (f a / c)) := by
    simpa only [sub_self, zero_mul, add_zero] using ht.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({a} : Set ℂ)ᶜ))
  unfold PoleLimit
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ a)
  have hwa := sub_ne_zero.mpr hw
  field_simp

/-- Limits at the three endpoint denominators for arbitrary
continuous numerators and regular remainders. Nonresonance is needed to
isolate such terms in the paper, but the limits themselves hold for any k. -/
theorem endpoint_limits (k : ℂ) (f g : ℂ → ℂ) :
    (ContinuousAt f (w₄ k) → ContinuousAt g (w₄ k) →
      PoleLimit (fun w => f w / (radial w k + 1) + g w) (w₄ k) (f (w₄ k))) ∧
    (ContinuousAt f (w₃ k) → ContinuousAt g (w₃ k) →
      PoleLimit (fun w => f w / (scaled w k + 1) + g w) (w₃ k) (f (w₃ k) / 2)) ∧
    (ContinuousAt f (w₂ k) → ContinuousAt g (w₂ k) →
      PoleLimit (fun w => f w / (angular w k + 1) + g w) (w₂ k) (f (w₂ k))) := by
  refine ⟨fun hf hg => ?_, fun hf hg => ?_, fun hf hg => ?_⟩
  · simp_rw [fun w => (endpoint_denominators w k).1]
    simpa only [one_mul, div_one] using basic_limit (w₄ k) 1 f g one_ne_zero hf hg
  · simp_rw [fun w => (endpoint_denominators w k).2.1]
    exact basic_limit (w₃ k) 2 f g (by norm_num) hf hg
  · simp_rw [fun w => (endpoint_denominators w k).2.2]
    simpa only [one_mul, div_one] using basic_limit (w₂ k) 1 f g one_ne_zero hf hg

end Cue.Cone
