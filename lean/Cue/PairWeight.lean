import Cue.PairChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The physical weight on the pair face of Section 4.3

Combine the actual Weyl density with the removed derivative factor.
The two signs of the half gap contribute equally. The following
identities use both signs and the Jacobian dq/dt = 3t on t > 0.
-/

noncomputable section
namespace Cue.PairWeight

open Complex ZeroLocus Physical PairChart Filter
open scoped Topology

/-- Weyl integrand before the global factor 1/(6(2π)^3). -/
def density (k : ℂ) (r a t γ : ℝ) : ℂ :=
  ((‖deriv (Λ (angles a t γ)) r‖^2 : ℝ) : ℂ)^k *
    ((‖Δ (0,angles a t γ)‖^2 : ℝ) : ℂ)

def amplitude (k : ℂ) (r a t γ : ℝ) : ℂ :=
  ((‖(r:ℂ)-unit γ‖^2 : ℝ) : ℂ)^k * ((‖product (unit γ) a t‖^2 : ℝ) : ℂ) *
    ((Real.sinc t ^ 2 : ℝ) : ℂ)

def coeff := 4 * (2/3 : ℝ) ^ (3/2 : ℝ)

theorem pair_gap (a t : ℝ) :
    ‖unit (a+t) - unit (a-t)‖^2 = 4*t^2 * Real.sinc t^2 := by
  have he : unit (a+t) - unit (a-t) = unit (a-t) * (exp (I * ((2*t:ℝ):ℂ)) - 1) := by
    simp only [unit_exp, mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  have ht : Real.sin t = t * Real.sinc t := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]
  rw [he, norm_mul, unit_norm, one_mul, norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, sq_abs, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), ht]
  ring

theorem vandermonde (a t γ : ℝ) :
    ‖Δ (0,angles a t γ)‖^2 =
      4*t^2 * Real.sinc t^2 * ‖product (unit γ) a t‖^2 := by
  change ‖(unit (a+t)-unit (a-t))*(unit (a+t)-unit γ)*(unit (a-t)-unit γ)‖^2 = _
  rw [mul_assoc, show (unit (a+t)-unit γ)*(unit (a-t)-unit γ) =
      product (unit γ) a t by rw [← product_eq]; ring,
    norm_mul, mul_pow, pair_gap]

theorem density_eq {r γ : ℝ} (h : (r:ℂ) ≠ unit γ) (a t : ℝ) (k : ℂ) :
    density k r a t γ = ((4*t^2:ℝ):ℂ) * amplitude k r a t γ *
      ((‖raw r a t γ‖^2:ℝ):ℂ)^k := by
  rw [density, lambda_norm h, mul_pow, ofReal_mul,
    mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _), vandermonde]
  unfold amplitude
  rw [ofReal_mul, ofReal_mul]
  ring

theorem density_even {r γ : ℝ} (h : (r:ℂ) ≠ unit γ) (a t : ℝ) (k : ℂ) :
    density k r a (-t) γ = density k r a t γ := by
  simp only [density_eq h, neg_sq, amplitude, Real.sinc_neg, product, gap,
    ofReal_neg, Complex.cos_neg, raw]

theorem q_deriv (t : ℝ) : HasDerivAt q (3*t) t := by
  convert (((hasDerivAt_pow 2 t).const_mul 3).div_const 2) using 1
  norm_num
  ring

theorem coefficient {t : ℝ} (ht : 0 ≤ t) : coeff * Real.sqrt (q t) = 8*t/3 := by
  have hs : (2/3:ℝ)^(3/2:ℝ) = 2/3 * Real.sqrt (2/3) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num : 0 < (2:ℝ)/3),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [coeff, hs, ← mul_assoc, mul_assoc, ← Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)/3),
    show (2/3:ℝ)*q t = t^2 by unfold q; ring, Real.sqrt_sq ht]
  ring

/-- Combining both signs of t, with the inverse Jacobian of q, gives
the exact q^(1/2) factor and the smooth amplitude before freezing. -/
theorem transformed {r γ : ℝ} (h : (r:ℂ) ≠ unit γ) (a : ℝ) {t : ℝ} (ht : 0 < t) (k : ℂ) :
    (density k r a t γ + density k r a (-t) γ) / ((deriv q t : ℝ) : ℂ) =
      ((coeff * Real.sqrt (q t) : ℝ) : ℂ) * amplitude k r a t γ *
        ((‖raw r a t γ‖^2:ℝ):ℂ)^k := by
  rw [density_even h, density_eq h, (q_deriv t).deriv, coefficient ht.le]
  push_cast
  field_simp [ofReal_ne_zero.mpr ht.ne']
  ring

/-- The frozen amplitude agrees with the one used in the cutoff identity. -/
theorem face (k : ℂ) {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) :
    amplitude k 1 0 0 γ = Chord.chordPower k γ := by
  have he : product (unit γ) 0 0 = (unit γ - 1)^2 := by simp [product, gap, unit_exp]
  have hu : exp (I * γ) = unit γ := by rw [unit_exp, mul_comm]
  have hc : (‖1-unit γ‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγ))
  rw [amplitude, Chord.chordPower, hu, ofReal_one, he, norm_pow, norm_sub_rev (unit γ),
    Real.sinc_zero, one_pow, ofReal_one, mul_one, cpow_add _ _ hc,
    show (4:ℂ) = ((4:ℕ):ℂ) by norm_num, cpow_natCast,
    show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, cpow_nat_mul]
  rw [pow_two ‖1-unit γ‖, ofReal_mul, mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  push_cast
  ring

/-- Convergence of the unfrozen amplitude, with all geometric
variables and the exponent varying at once. -/
theorem face_limit {X : Type*} {l : Filter X} {r a t γ : X → ℝ} {k : X → ℂ}
    {γ₀ : ℝ} {k₀ : ℂ} (hr : Tendsto r l (𝓝 1)) (ha : Tendsto a l (𝓝 0))
    (ht : Tendsto t l (𝓝 0)) (hγ : Tendsto γ l (𝓝 γ₀)) (hk : Tendsto k l (𝓝 k₀))
    (hsep : (1:ℂ) ≠ unit γ₀) :
    Tendsto (fun x => amplitude (k x) (r x) (a x) (t x) (γ x)) l
      (𝓝 (Chord.chordPower k₀ γ₀)) := by
  have hu : Continuous unit := by unfold unit x; fun_prop
  have hf : Continuous fun x : ℝ × ℝ × ℝ => product (unit x.2.2) x.1 x.2.1 := by
    unfold product gap
    fun_prop
  have hm := (hf.tendsto (0,0,γ₀)).comp (ha.prodMk_nhds (ht.prodMk_nhds hγ))
  have hg := (hu.tendsto _).comp hγ
  have hp : 0 < ‖((1:ℝ):ℂ)-unit γ₀‖^2 := by
    rw [ofReal_one]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsep)) _
  rw [← face k₀ hsep]
  exact ((((hr.ofReal.sub hg).norm.pow 2).ofReal.cpow hk
      (ofReal_mem_slitPlane.mpr hp)).mul (hm.norm.pow 2).ofReal).mul
    ((((Real.continuous_sinc.tendsto _).comp ht).pow 2).ofReal)
end Cue.PairWeight
