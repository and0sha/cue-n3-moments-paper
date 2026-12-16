import Cue.Physical
import Cue.Chord

/-!
# The pair chart of Section 4.3

Here t is the signed half gap of the first pair, a its mean angle,
and γ the remaining eigenangle. The Taylor estimates use ordinary
absolute values and constants uniform away from the triple collision.
-/

noncomputable section
namespace Cue.PairChart

open Complex ZeroLocus Physical Filter
open scoped Topology

def angles (a t γ : ℝ) : Angles := (a+t,a-t,γ)

def unit (a : ℝ) := x 0 a

def gap (t : ℝ) : ℂ := 2 * (1 - cos t)

def product (r : ℂ) (a t : ℝ) :=
  (r - unit a)^2 + r * unit a * gap t

def raw (r : ℂ) (a t γ : ℝ) :=
  2 * (r - unit a) + unit a * gap t + product r a t / (r - unit γ)

def q (t : ℝ) := 3 * t^2 / 2

def z (a t γ : ℝ) := -2*a + t^2 * ((1 - unit γ)⁻¹).im

def linear (r a t γ : ℝ) : ℂ :=
  ((r:ℂ)^2 - 1) + q t + z a t γ * I

theorem unit_exp (a : ℝ) : unit a = exp ((a:ℂ) * I) := by simp [unit, x]

theorem unit_norm (a : ℝ) : ‖unit a‖ = 1 := by
  rw [unit_exp, norm_exp_ofReal_mul_I]

theorem split (a t : ℝ) :
    unit (a+t) + unit (a-t) = unit a * (2 - gap t) ∧
    unit (a+t) * unit (a-t) = unit a ^ 2 := by
  simp only [unit_exp, gap, Complex.cos, ofReal_add, ofReal_sub]
  constructor
  · rw [add_mul, exp_add, sub_eq_add_neg, add_mul, exp_add]
    ring
  · rw [← exp_add]
    rw [show ((a:ℂ)+t)*I + (a-t)*I = (a:ℂ)*I + a*I by ring, exp_add, sq]

theorem product_eq (r : ℂ) (a t : ℝ) :
    (r - unit (a+t)) * (r - unit (a-t)) = product r a t := by
  unfold product
  linear_combination -r * (split a t).1 + (split a t).2

theorem cubic_factor {r : ℂ} {γ : ℝ} (h : r ≠ unit γ) (a t : ℝ) :
    deriv (cubic (angles a t γ)) r = (r - unit γ) * raw r a t γ := by
  rw [(cubic_deriv _ _).deriv, raw, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr h),
    ← product_eq]
  change 3*r^2 - 2*r*(unit (a+t) + unit (a-t) + unit γ) +
    (unit (a+t) * unit (a-t) + unit (a+t) * unit γ + unit (a-t) * unit γ) = _
  linear_combination (unit γ - r) * (split a t).1

theorem lambda_norm {r : ℂ} {γ : ℝ} (h : r ≠ unit γ) (a t : ℝ) :
    ‖deriv (Λ (angles a t γ)) r‖ = ‖r - unit γ‖ * ‖raw r a t γ‖ := by
  rw [deriv_norm, cubic_factor h, norm_mul]

theorem inv_re_eq {γ : ℝ} (h : (1 : ℂ) ≠ unit γ) :
    ((1 - unit γ)⁻¹).re = 1/2 := by
  have hsq : normSq (unit γ) = 1 := by rw [← Complex.sq_norm, unit_norm, one_pow]
  rw [inv_re, div_eq_div_iff (normSq_pos.mpr (sub_ne_zero.mpr h)).ne' (by norm_num),
      normSq_sub, hsq]
  simp
  ring

theorem linear_eq {γ : ℝ} (h : (1 : ℂ) ≠ unit γ) (r a t : ℝ) :
    linear r a t γ =
      ((r:ℂ)^2 - 1) - 2*(a*I) + (t:ℂ)^2 * (1 + (1 - unit γ)⁻¹) := by
  have hv := re_add_im ((1 - unit γ)⁻¹)
  rw [inv_re_eq h] at hv
  unfold linear q z
  push_cast at *
  linear_combination (t:ℂ)^2 * hv

theorem gap_bound {t : ℝ} (ht : |t| ≤ 1) :
    ‖gap t - (t:ℂ)^2‖ ≤ (t^2)^2 := by
  have hc := Complex.cos_bound (x := t) (by simpa [norm_real,Real.norm_eq_abs])
  rw [show gap t - (t:ℂ)^2 = -2 * (cos t - (1 - (t:ℂ)^2 / 2)) by unfold gap; ring,
    norm_mul, norm_neg, norm_ofNat]
  rw [norm_real, Real.norm_eq_abs, show |t|^4 = (t^2)^2 by rw [← pow_mul, Even.pow_abs (by decide)]] at hc
  linarith [sq_nonneg (t^2)]

theorem unit_bounds {a : ℝ} (ha : |a| ≤ 1) :
    ‖unit a - 1‖ ≤ 2 * |a| ∧ ‖unit a - 1 - a * I‖ ≤ |a|^2 := by
  have he : ‖(a:ℂ)*I‖ = |a| := by simp [norm_real,Real.norm_eq_abs]
  rw [unit_exp, ← he]
  exact ⟨norm_exp_sub_one_le (by rwa [he]), norm_exp_sub_one_sub_id_le (by rwa [he])⟩

private theorem taylor_base {r a t γ : ℝ} (hγ : (1 : ℂ) ≠ unit γ)
    (hg : (r : ℂ) ≠ unit γ) :
    raw r a t γ - linear r a t γ =
      (-(r-1:ℂ)^2 - 2*(unit a - 1 - a*I) +
        (unit a - 1) * (t:ℂ)^2 + unit a * (gap t - (t:ℂ)^2)) +
      (((r:ℂ)-unit a)^2 + ((r:ℂ)*unit a-1) * (t:ℂ)^2 +
        r*unit a * (gap t - (t:ℂ)^2)) * ((r:ℂ)-unit γ)⁻¹ -
      ((r:ℂ)-1)*(t:ℂ)^2 * ((r:ℂ)-unit γ)⁻¹ * (1 - unit γ)⁻¹ := by
  have hi : ((r:ℂ)-unit γ)⁻¹ - (1-unit γ)⁻¹ =
      -((r:ℂ)-1)*((r:ℂ)-unit γ)⁻¹ * (1-unit γ)⁻¹ := by
    field_simp [sub_ne_zero.mpr hγ, sub_ne_zero.mpr hg]
    ring
  rw [linear_eq hγ, raw, product, div_eq_mul_inv]
  linear_combination (t:ℂ)^2 * hi

/-- The constant is uniform in the mean angle, radial displacement,
signed half gap and all third eigenvalues satisfying the two displayed
inverse-distance bounds. -/
theorem taylor_bound {r a t γ H K : ℝ} (hH : H ≤ 1)
    (hr : |r-1| ≤ H) (ha : |a| ≤ H) (ht : t^2 ≤ H)
    (hγ : (1:ℂ) ≠ unit γ) (hg : (r:ℂ) ≠ unit γ)
    (hk : ‖(1-unit γ)⁻¹‖ ≤ K) (hk' : ‖((r:ℂ)-unit γ)⁻¹‖ ≤ K) :
    ‖raw r a t γ - linear r a t γ‖ ≤ (6 + 14*K + K^2) * H^2 := by
  have h₀ := (abs_nonneg a).trans ha
  have hk₀ := (norm_nonneg _).trans hk
  have hr₀ : ‖(r:ℂ)-1‖ ≤ H := by
    simpa only [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs] using hr
  have hr' : ‖(r:ℂ)‖ ≤ 2 := by
    have := norm_sub_norm_le ((r:ℂ)) 1
    rw [norm_one] at this
    linarith
  have hu := unit_bounds (ha.trans hH)
  have hu₁ := hu.1.trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
  have hu₂ := hu.2.trans (pow_le_pow_left₀ (abs_nonneg _) ha 2)
  have ht₁ : |t| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  have hw := (gap_bound ht₁).trans (pow_le_pow_left₀ (sq_nonneg _) ht 2)
  have hru : ‖(r:ℂ)-unit a‖ ≤ 3*H := by
    rw [show (r:ℂ)-unit a = ((r:ℂ)-1)-(unit a-1) by ring]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hru' : ‖(r:ℂ)*unit a-1‖ ≤ 3*H := by
    rw [show (r:ℂ)*unit a-1 = ((r:ℂ)-1)*unit a+(unit a-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, unit_norm]
    linarith
  rw [taylor_base hγ hg]
  refine (norm_sub_le _ _).trans ?_
  grw [norm_add_le, norm_add_le, norm_add_le, norm_sub_le, norm_mul, norm_mul, norm_mul]
  simp only [norm_mul,norm_neg,norm_pow, unit_norm,norm_ofNat]
  grw [norm_add_le, norm_add_le]
  simp only [norm_mul,norm_pow, unit_norm]
  rw [norm_real, Real.norm_eq_abs, sq_abs]
  grw [hr₀, hu₂, hu₁, hw, hru, hru', hr', ht, hk', hk]
  exact le_of_eq (by ring)

def constant (K : ℝ) := (6 + 14*K + K^2) * K^2

def model (σ y v : ℝ) : ℂ := 1 + σ * (y:ℂ) + v * I

def leading (σ b a t γ : ℝ) : ℂ := (σ:ℂ) * b + q t + z a t γ * I

private theorem away {γ r K : ℝ} (hk : 1 ≤ K) (hsep : 2 ≤ K * ‖1 - unit γ‖)
    (hr : K * |r-1| ≤ 1) :
    (r:ℂ) ≠ unit γ ∧ ‖((r:ℂ)-unit γ)⁻¹‖ ≤ K := by
  have hk' : 0 < K := by linarith
  have h₁ : ‖1 - unit γ‖ ≤ |r-1| + ‖(r:ℂ)-unit γ‖ := by
    calc
      _ = ‖(1-(r:ℂ))+((r:ℂ)-unit γ)‖ := by ring_nf
      _ ≤ ‖1-(r:ℂ)‖ + ‖(r:ℂ)-unit γ‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have h₂ : 1 ≤ K * ‖(r:ℂ)-unit γ‖ := by
    linarith [mul_le_mul_of_nonneg_left h₁ hk'.le]
  have h₃ : (r:ℂ) ≠ unit γ := by
    intro he
    norm_num [he] at h₂
  refine ⟨h₃, ?_⟩
  rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h₃))]
  exact h₂

private theorem distance {σ b : ℝ} (hs : |σ| = 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (Real.sqrt (1 + σ*b))^2 = 1 + σ*b ∧ |Real.sqrt (1 + σ*b)-1| ≤ b := by
  have h : |σ*b| = b := by rw [abs_mul, hs, one_mul, abs_of_nonneg hb]
  have h₁ := Real.sq_sqrt (show 0 ≤ 1 + σ*b by linarith [neg_le_abs (σ*b)])
  refine ⟨h₁, ?_⟩
  have h₂ := congrArg abs (show (Real.sqrt (1 + σ*b)-1)*(Real.sqrt (1 + σ*b)+1) =
      σ*b by linarith)
  rw [abs_mul, h, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1 + σ*b)+1)] at h₂
  nlinarith [mul_nonneg (abs_nonneg (Real.sqrt (1+σ*b)-1)) (Real.sqrt_nonneg (1+σ*b))]

/-- Actual radius r = √(1+σb). The entire pair chart estimate only needs
the separation of the third eigenvalue and the size b + q + |z|. -/
theorem chart {σ b a t γ K T : ℝ} (hs : |σ| = 1) (hb : 0 ≤ b)
    (hk : 1 ≤ K) (hsep : 2 ≤ K * ‖1 - unit γ‖)
    (hT : b + q t + |z a t γ| ≤ T) (hsmall : K*T ≤ 1) :
    let r := Real.sqrt (1+σ*b)
    ‖deriv (Λ (angles a t γ)) r‖ = ‖(r:ℂ) - unit γ‖ * ‖raw r a t γ‖ ∧
    ‖raw r a t γ - leading σ b a t γ‖ ≤ constant K * T^2 := by
  intro r
  have hk₀ : 0 ≤ K := by linarith
  have ht : t^2 ≤ q t := by unfold q; nlinarith [sq_nonneg t]
  have hb' : b ≤ T := by linarith [sq_nonneg t, abs_nonneg (z a t γ)]
  have hT' : T ≤ K*T := le_mul_of_one_le_left (hb.trans hb') hk
  have hr : r^2 = 1+σ*b ∧ |r-1| ≤ b := distance hs hb (by linarith)
  obtain ⟨hg,hk'⟩ := away hk hsep ((mul_le_mul_of_nonneg_left
      (hr.2.trans hb') hk₀).trans hsmall)
  obtain ⟨hγ,hk''⟩ := away (r := 1) hk hsep (by simp)
  rw [ofReal_one] at hγ hk''
  have ha : |a| ≤ K*T := by
    have h₁ : 2 * |a| ≤ t^2 * K + |z a t γ| := by
      have he : 2 * a = t^2 * ((1 - unit γ)⁻¹).im - z a t γ := by unfold z; ring
      rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul, he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_sq]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        ((abs_im_le_norm _).trans hk'') (sq_nonneg _)) _
    nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ T by
      linarith [abs_nonneg (z a t γ)]) hk₀]
  have he : leading σ b a t γ = linear r a t γ := by
    unfold leading linear
    rw [← ofReal_pow, hr.1]
    push_cast
    ring
  rw [he, constant, mul_assoc, ← mul_pow]
  exact ⟨lambda_norm hg a t, taylor_bound hsmall (hr.2.trans (hb'.trans hT')) ha
    (by linarith [abs_nonneg (z a t γ)]) hγ hg hk'' hk'⟩

/-- The polar radius, computed using the sign-independent norm. -/
theorem radius {σ : ℝ} (hs : |σ| = 1) (b v : ℝ) :
    ‖σ * (b:ℂ) + v * I‖ = Real.sqrt (b^2 + v^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, normSq_apply]
  have hs' : σ^2 = 1 := by rw [← sq_abs, hs, one_pow]
  simp
  ring_nf
  rw [hs', one_mul]

/-- The actual reduced derivative is bounded away from zero after
division by ρ on the outer sector ρ ≥ 4q. The size restrictions on ρ
are independent of the third angle within a separated chart. -/
theorem outer {σ b a t γ K : ℝ} (hs : |σ| = 1) (hb : 0 ≤ b)
    (hk : 1 ≤ K) (hsep : 2 ≤ K * ‖1 - unit γ‖)
    {ρ : ℝ} (hρ : ρ = Real.sqrt (b^2 + (z a t γ)^2))
    (hq : 4 * q t ≤ ρ) (h₁ : K * (3*ρ) ≤ 1) (h₂ : 36 * constant K * ρ ≤ 1) :
    ρ / 2 ≤ ‖raw (Real.sqrt (1+σ*b)) a t γ‖ := by
  have hq₀ : 0 ≤ q t := by unfold q; positivity
  have hn : ‖σ * (b:ℂ) + z a t γ * I‖ = ρ := (radius hs _ _).trans hρ.symm
  have hT : b + q t + |z a t γ| ≤ 3*ρ := by
    have hre := abs_re_le_norm (σ * (b:ℂ) + z a t γ * I)
    have him := abs_im_le_norm (σ * (b:ℂ) + z a t γ * I)
    rw [hn] at hre him
    simp [abs_mul, hs, abs_of_nonneg hb] at hre him
    linarith
  have ht := (chart hs hb hk hsep hT h₁).2
  have hl : ρ - q t ≤ ‖leading σ b a t γ‖ := by
    have hh := norm_sub_norm_le ((σ:ℂ)*b + z a t γ * I) (-(q t:ℂ))
    rw [hn, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hq₀, sub_neg_eq_add] at hh
    simpa only [leading, add_right_comm (σ * (b:ℂ))] using hh
  have hu := norm_sub_norm_le (leading σ b a t γ) (raw (Real.sqrt (1+σ*b)) a t γ)
  rw [norm_sub_rev] at hu
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ρ by linarith)]

/-- Uniform convergence estimate on every bounded scaled half-disk.
The coordinate constraints state b = qy, z = qv, with q > 0. -/
theorem inner {σ a t γ y v K B : ℝ} (hs : |σ| = 1) (hy : 0 ≤ y)
    (hk : 1 ≤ K) (hsep : 2 ≤ K * ‖1 - unit γ‖)
    (hq : 0 < q t) (hz : z a t γ = q t * v) (hB : y + 1 + |v| ≤ B)
    (hsmall : K*(q t * B) ≤ 1) :
    ‖raw (Real.sqrt (1+σ*(q t*y))) a t γ / q t - model σ y v‖ ≤
      constant K * B^2 * q t := by
  have ht : q t * y + q t + |z a t γ| ≤ q t * B := by
    rw [hz, abs_mul, abs_of_pos hq]
    linarith [mul_le_mul_of_nonneg_left hB hq.le]
  have he : (q t:ℂ) * model σ y v = leading σ (q t*y) a t γ := by
    unfold model leading
    rw [hz]
    push_cast
    ring
  rw [div_sub' (ofReal_ne_zero.mpr hq.ne'), he, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos hq, div_le_iff₀ hq]
  refine ((chart hs (mul_nonneg hq.le hy) hk hsep ht hsmall).2).trans_eq ?_
  ring

theorem model_sq (σ y v : ℝ) :
    ‖model σ y v‖^2 = v^2 + (1 + σ*y)^2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [model]
  ring

/-- On y ≥ 0 there is a single scaled zero on the minus side. -/
theorem model_zero {σ y v : ℝ} (hs : |σ| = 1) (hy : 0 ≤ y) :
    model σ y v = 0 ↔ σ = -1 ∧ y = 1 ∧ v = 0 := by
  have hs' := abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [model] at hre him
    rcases hs' with rfl|rfl
    · linarith
    · exact ⟨rfl, by linarith, him⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [model]

/-- Squared distances are preserved, so the linear model is uniformly
nondegenerate, including at (1,0) on the minus side. -/
theorem model_isometry {σ : ℝ} (hs : |σ| = 1) (y v y' v' : ℝ) :
    ‖model σ y v - model σ y' v'‖ =
      Real.sqrt ((y-y')^2 + (v-v')^2) := by
  rw [← radius hs]
  congr 1
  unfold model
  push_cast
  ring
end Cue.PairChart
