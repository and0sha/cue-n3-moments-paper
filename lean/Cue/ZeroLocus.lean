import Cue.Tangency
import Cue.Reversal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Regularity at zeros of the Weyl integrand in Section 3.1

On the moving torus B = e₃ conj(A), so the factor that can be singular
in the j-th Euler derivative is kernel k 0 j A. The other factors are
polynomials and powers of the nonvanishing e₃. Allowing a power of A in
the denominator as well closes this family under real differentiation.
-/

open Filter Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Cue.ZeroLocus

/-- The value at zero is zero in the range used below. -/
def kernel (k : ℂ) (i j : ℕ) (z : ℂ) :=
  (z * conj z)^k / (z^i * (conj z)^j)

variable {k z : ℂ} {i j : ℕ}

theorem kernel_zero (hk : 0 < k.re) (i j : ℕ) : kernel k i j 0 = 0 := by
  have hk' : k ≠ 0 := by intro h; simp [h] at hk
  simp [kernel, Complex.zero_cpow hk']

theorem norm_kernel (h : (i : ℝ) + j < 2 * k.re) (z : ℂ) :
    ‖kernel k i j z‖ = ‖z‖ ^ (2 * k.re - i - j) := by
  have hk : 0 < k.re := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  by_cases hz : z = 0
  · rw [hz, kernel_zero hk, norm_zero, Real.zero_rpow (by linarith)]
  have hn := norm_ne_zero_iff.mpr hz
  unfold kernel
  rw [mul_conj, norm_div, norm_mul, norm_pow, norm_pow, norm_conj,
    norm_cpow_eq_rpow_re_of_nonneg (normSq_nonneg z) hk.ne',
    ← Complex.sq_norm, Real.rpow_sub_natCast hn, Real.rpow_sub_natCast hn,
    div_mul_eq_div_div, ← Real.rpow_natCast_mul (norm_nonneg z)]
  norm_num


/-- Real differential, written in the dz and d(conj z) basis. -/
def D (k : ℂ) (i j : ℕ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((k - i) * kernel k (i+1) j z) • ContinuousLinearMap.id ℝ ℂ +
    ((k - j) * kernel k i (j+1) z) • (conjCLE : ℂ →L[ℝ] ℂ)

theorem kernel_hasFDerivAt_of_ne_zero (k : ℂ) (i j : ℕ) (hz : z ≠ 0) :
    HasFDerivAt (kernel k i j) (D k i j z) z := by
  have hc : conj z ≠ 0 := by simpa using hz
  have hsl : z * conj z ∈ slitPlane := by
    rw [mul_conj, ofReal_mem_slitPlane, normSq_pos]; exact hz
  have dh := hasFDerivAt_id (𝕜 := ℝ) z
  have dc := conjCLE.hasFDerivAt (x := z)
  have hh := (Complex.hasStrictDerivAt_cpow_const (c := k) hsl).hasDerivAt.comp_hasFDerivAt
    (f := id * ⇑conjCLE) z (dh.mul dc)
  have hi := (hasDerivAt_zpow (-(i : ℤ)) z (.inl hz)).comp_hasFDerivAt (f := id) z dh
  have hj := (hasDerivAt_zpow (-(j : ℤ)) (conj z) (.inl hc)).comp_hasFDerivAt (f := ⇑conjCLE) z dc
  convert (hh.mul hi).mul hj using 1
  · funext x
    simp only [kernel, Pi.mul_apply, Function.comp_apply, id_eq, conjCLE_apply, zpow_neg,
      zpow_natCast, div_eq_mul_inv, mul_inv, mul_assoc]
  · apply ContinuousLinearMap.ext
    intro x
    simp only [D, kernel, Pi.mul_apply, Function.comp_apply, id_eq, conjCLE_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, Int.cast_neg, Int.cast_natCast, pow_succ,
      Complex.cpow_sub k 1 (mul_ne_zero hz hc), Complex.cpow_one, zpow_sub₀ hz,
      zpow_sub₀ hc, zpow_one, zpow_neg, zpow_natCast]
    field_simp
    ring

theorem kernel_continuous (h : (i : ℝ) + j < 2 * k.re) :
    Continuous (kernel k i j) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hk : 0 < k.re := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    have hp : 0 < 2 * k.re - i - j := by linarith
    unfold ContinuousAt
    rw [kernel_zero hk, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_kernel h]
    simpa only [norm_zero, Real.zero_rpow hp.ne'] using
      (continuous_norm.rpow_const (p := 2 * k.re - i - j)
        (fun _ : ℂ => Or.inr hp.le)).tendsto (0 : ℂ)
  exact (kernel_hasFDerivAt_of_ne_zero k i j hz).continuousAt

theorem kernel_hasFDerivAt_zero (h : (i : ℝ) + j + 1 < 2 * k.re) :
    HasFDerivAt (kernel k i j) (0 : ℂ →L[ℝ] ℂ) 0 := by
  have hk : 0 < k.re := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hp : 0 < 2 * k.re - i - j - 1 := by linarith
  rw [hasFDerivAt_iff_tendsto]
  simp only [kernel_zero hk, sub_zero, ContinuousLinearMap.zero_apply, norm_kernel
    (show (i : ℝ) + j < 2 * k.re by linarith)]
  have heq (x : ℂ) : ‖x‖⁻¹ * ‖x‖ ^ (2 * k.re - i - j) =
      ‖x‖ ^ (2 * k.re - i - j - 1) := by
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow hp.ne']
    rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr hx), div_eq_mul_inv, mul_comm]
  simp only [heq]
  simpa only [norm_zero, Real.zero_rpow hp.ne'] using
    (continuous_norm.rpow_const (p := 2 * k.re - i - j - 1)
      (fun _ : ℂ => Or.inr hp.le)).tendsto (0 : ℂ)

theorem kernel_hasFDerivAt (h : (i : ℝ) + j + 1 < 2 * k.re) (z : ℂ) :
    HasFDerivAt (kernel k i j) (D k i j z) z := by
  by_cases hz : z = 0
  · subst z
    have hk : 0 < k.re := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    have hd : D k i j 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [D, kernel_zero hk]
    rw [hd]
    exact kernel_hasFDerivAt_zero h
  exact kernel_hasFDerivAt_of_ne_zero k i j hz

/-- Each differentiation consumes one power of the distance to zero.
The estimate and regularity include the zero locus. -/
theorem kernel_contDiff {n : ℕ} (h : (i : ℝ) + j + n < 2 * k.re) :
    ContDiff ℝ n (kernel k i j) := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply kernel_continuous
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hx := kernel_hasFDerivAt (i := i) (j := j) (k := k)
      (by push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨fun z => (hx z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (kernel k i j) = D k i j from funext fun z => (hx z).fderiv]
    have h₁ := ih (i := i+1) (j := j) (by push_cast at h ⊢; linarith)
    have h₂ := ih (i := i) (j := j+1) (by push_cast at h ⊢; linarith)
    exact ((contDiff_const.mul h₁).smul contDiff_const).add
      ((contDiff_const.mul h₂).smul contDiff_const)

/-- Joint regularity of the kernel, as a function of the real coordinates of A.
No local assumption on the zero set of A enters. -/
theorem kernel_six (hk : 3 < k.re) (hj : j ≤ 6) :
    ContDiff ℝ (↑(6 - j : ℕ)) (kernel k 0 j) := by
  apply kernel_contDiff
  rw [Nat.cast_sub hj]
  norm_num
  linarith

/-! ## The actual moving torus in logarithmic radial coordinates -/

abbrev Angles := ℝ × ℝ × ℝ
abbrev Point := ℝ × Angles

def u (p : Point) : ℂ := exp (p.1 : ℂ)
def x (t θ : ℝ) : ℂ := exp ((t : ℂ) / 2 + (θ : ℂ) * I)
def x₁ (p : Point) := x p.1 p.2.1
def x₂ (p : Point) := x p.1 p.2.2.1
def x₃ (p : Point) := x p.1 p.2.2.2
def e₁ (p : Point) := x₁ p + x₂ p + x₃ p
def e₂ (p : Point) := x₁ p * x₂ p + x₁ p * x₃ p + x₂ p * x₃ p
def e₃ (p : Point) := x₁ p * x₂ p * x₃ p
def Δ (p : Point) := (x₁ p - x₂ p) * (x₁ p - x₃ p) * (x₂ p - x₃ p)
def A (p : Point) := 3 - 2 * e₁ p + e₂ p
def B (p : Point) := 3 * e₃ p - 2 * u p * e₂ p + (u p)^2 * e₁ p

def coordinates (k : ℂ) (p : Point) (m : Idx) : ℂ :=
  match m.val with
  | 0 => 1
  | 1 => e₁ p
  | 2 => e₂ p
  | 3 => e₃ p
  | 4 => k
  | _ => u p

def evalAt (k : ℂ) (p : Point) := Period.atPoint (coordinates k p)

/-- Pullback with the constant factor omitted, including the overall minus
sign. In particular Δ²/e₃² is *negative* on distinct unit roots. -/
def weight (k : ℂ) (p : Point) : ℂ :=
  Δ p ^ 2 / e₃ p ^ 2 * (A p * conj (A p))^k

/-- Use q = (Period.q 1 Period.k j).denote for the j-th fixed-x Euler jet. -/
def jet (k : ℂ) (j : ℕ) (q : Ring6) (p : Point) : ℂ :=
  weight k p * evalAt k p q / (B p)^j

theorem x_ne (t θ : ℝ) : x t θ ≠ 0 := exp_ne_zero _

theorem e₃_ne (p : Point) : e₃ p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (x_ne _ _) (x_ne _ _)) (x_ne _ _)

theorem x_conj (t θ : ℝ) : x t θ * conj (x t θ) = exp (t : ℂ) := by
  rw [x, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_add, map_div₀, map_ofNat, map_mul, conj_ofReal, conj_I]
  ring

theorem B_conj (p : Point) : B p = e₃ p * conj (A p) := by
  have h₁ : x₁ p * conj (x₁ p) = u p := x_conj _ _
  have h₂ : x₂ p * conj (x₂ p) = u p := x_conj _ _
  have h₃ : x₃ p * conj (x₃ p) = u p := x_conj _ _
  unfold B A e₁ e₂ e₃
  simp only [map_add, map_sub, map_mul, map_ofNat]
  linear_combination
    (2 * x₂ p * x₃ p - x₂ p * conj (x₂ p) * x₃ p - x₃ p * conj (x₃ p) * x₂ p) * h₁ +
    (2 * x₁ p * x₃ p - u p * x₃ p - x₃ p * conj (x₃ p) * x₁ p) * h₂ +
    (2 * x₁ p * x₂ p - u p * x₁ p - u p * x₂ p) * h₃

theorem regular_form (k : ℂ) (j : ℕ) (q : Ring6) (p : Point) :
    jet k j q p = Δ p ^ 2 * evalAt k p q * (e₃ p ^ (2+j))⁻¹ * kernel k 0 j (A p) := by
  simp only [jet, weight, B_conj, kernel, pow_zero, one_mul, mul_pow, pow_add,
    div_eq_mul_inv, mul_inv]
  ring

variable {n : WithTop ℕ∞}

private theorem smooth_x {θ : Point → ℝ} (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ n (fun p : Point => x p.1 (θ p)) := by
  unfold x
  simp only [div_eq_mul_inv]
  exact Complex.contDiff_exp.comp
    (((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).add
      ((ofRealCLM.contDiff.comp hθ).mul contDiff_const))

theorem smooth_x₁ : ContDiff ℝ n x₁ := smooth_x contDiff_snd.fst
theorem smooth_x₂ : ContDiff ℝ n x₂ := smooth_x contDiff_snd.snd.fst
theorem smooth_x₃ : ContDiff ℝ n x₃ := smooth_x contDiff_snd.snd.snd
theorem smooth_e₁ : ContDiff ℝ n e₁ := (smooth_x₁.add smooth_x₂).add smooth_x₃
theorem smooth_e₂ : ContDiff ℝ n e₂ :=
  ((smooth_x₁.mul smooth_x₂).add (smooth_x₁.mul smooth_x₃)).add (smooth_x₂.mul smooth_x₃)
theorem smooth_e₃ : ContDiff ℝ n e₃ := (smooth_x₁.mul smooth_x₂).mul smooth_x₃
theorem smooth_Δ : ContDiff ℝ n Δ :=
  ((smooth_x₁.sub smooth_x₂).mul (smooth_x₁.sub smooth_x₃)).mul (smooth_x₂.sub smooth_x₃)
theorem smooth_A : ContDiff ℝ n A :=
  (contDiff_const.sub (contDiff_const.mul smooth_e₁)).add smooth_e₂
theorem smooth_u : ContDiff ℝ n u := Complex.contDiff_exp.comp (ofRealCLM.contDiff.comp contDiff_fst)

theorem smooth_variable (k : ℂ) (m : Idx) :
    ContDiff ℝ n (fun p => coordinates k p m) := by
  fin_cases m
  · exact contDiff_const
  · exact smooth_e₁
  · exact smooth_e₂
  · exact smooth_e₃
  · exact contDiff_const
  · exact smooth_u

theorem smooth_evalAt (k : ℂ) (q : Ring6) :
    ContDiff ℝ n (fun p => evalAt k p q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [evalAt, Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact contDiff_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a m ha =>
    have hx (p : Point) : evalAt k p (MvPolynomial.X m) = coordinates k p m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, hx]
    exact ha.mul (smooth_variable k m)

theorem jet_contDiff (hk : 3 < k.re) (hj : j ≤ 6) (q : Ring6) :
    ContDiff ℝ (↑(6-j : ℕ)) (jet k j q) := by
  rw [funext (regular_form k j q)]
  exact (((smooth_Δ.pow 2).mul (smooth_evalAt k q)).mul
    ((smooth_e₃.pow _).inv (fun p => pow_ne_zero _ (e₃_ne p)))).mul
    ((kernel_six hk hj).comp smooth_A)

/-- Evaluating the input polynomials gives the preceding analytic expressions. -/
theorem eval_A (k : ℂ) (p : Point) : evalAt k p Period.A.denote = A p := by
  simp only [Period.A, Period.e₀, Period.e₁, Period.e₂, evalAt, Period.atPoint,
    Poly.denote_add, Poly.denote_sub, Poly.denote_mul, Poly.denote_var,
    Period.nat_2, Period.nat_3, map_add, map_sub, map_mul, map_ofNat,
    MvPolynomial.eval₂Hom_X']
  change 3 * (1 : ℂ) - 2 * e₁ p + e₂ p = _
  rw [mul_one]
  rfl

theorem eval_B (k : ℂ) (p : Point) : evalAt k p Period.B.denote = B p := by
  simp only [Period.B, Period.e₃, Period.e₁, Period.e₂, Period.u, evalAt, Period.atPoint,
    Poly.denote_add, Poly.denote_sub, Poly.denote_mul, Poly.denote_var, Poly.denote_pow,
    Period.nat_2, Period.nat_3, map_add, map_sub, map_mul, map_ofNat, map_pow,
    MvPolynomial.eval₂Hom_X']
  rfl

theorem weight_contDiff (hk : 3 < k.re) : ContDiff ℝ 6 (weight k) := by
  have h := jet_contDiff hk (j := 0) (by decide) 1
  simpa only [show (6 - 0 : ℕ) = 6 by decide, Nat.cast_ofNat,
    show jet k 0 1 = weight k by funext p; simp [jet]] using h

/-! ## Integration along any one angle -/

def circle (m : Fin 3) (t a b θ : ℝ) : Point :=
  match m.val with
  | 0 => (t, θ, a, b)
  | 1 => (t, a, θ, b)
  | _ => (t, a, b, θ)

theorem smooth_circle (m : Fin 3) (t a b : ℝ) : ContDiff ℝ n (circle m t a b) := by
  fin_cases m
  · exact contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  · exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  · exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem x_periodic (t θ : ℝ) : x t (θ + 2 * Real.pi) = x t θ := by
  simp only [x, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, ← add_assoc,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem jet_periodic (k : ℂ) (j : ℕ) (q : Ring6) (m : Fin 3) (t a b θ : ℝ) :
    jet k j q (circle m t a b (θ + 2 * Real.pi)) = jet k j q (circle m t a b θ) := by
  have hp : coordinates k (circle m t a b (θ + 2 * Real.pi)) = coordinates k (circle m t a b θ) := by
    funext i
    unfold coordinates
    fin_cases m <;> simp [e₁, e₂, e₃, u, x₁, x₂, x₃, circle, x_periodic]
  unfold jet evalAt
  rw [hp]
  fin_cases m <;>
    simp [weight, A, B, Δ, e₁, e₂, e₃, u, x₁, x₂, x₃, circle, x_periodic]

/-- The coefficient along an angular circle after contraction by
xᵢ^d ∂/∂xᵢ, omitting a constant. The values d = 0,1,2 give E,H,F.
Use j = 5 for the certificate field and j ≤ 5 for the moving cycle. -/
def flux (k : ℂ) (j : ℕ) (q : Ring6) (d : ℕ) (m : Fin 3) (t a b θ : ℝ) : ℂ :=
  jet k j q (circle m t a b θ) * (x t θ)^d / x t θ

theorem flux_C1 (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6)
    (d : ℕ) (m : Fin 3) (t a b : ℝ) : ContDiff ℝ 1 (flux k j q d m t a b) := by
  have h : ContDiff ℝ 1 (jet k j q) := by
    apply (jet_contDiff hk (show j ≤ 6 by omega) q).of_le
    exact_mod_cast (show 1 ≤ 6 - j by omega)
  have hx : ContDiff ℝ 1 (x t) :=
    Complex.contDiff_exp.comp (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
  unfold flux
  simp only [div_eq_mul_inv]
  exact ((h.comp (smooth_circle m t a b)).mul (hx.pow d)).mul (hx.inv (x_ne t))

theorem angular_exact (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6)
    (d : ℕ) (m : Fin 3) (t a b θ₀ : ℝ) :
    (∫ θ : ℝ in θ₀..θ₀ + 2 * Real.pi, deriv (flux k j q d m t a b) θ) = 0 := by
  have h := flux_C1 hk hj q d m t a b
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _ => h.differentiable_one y)
    ((h.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp only [flux, jet_periodic, x_periodic, sub_self]

private theorem one_sub_x {t : ℝ} (ht : t < 0) (θ : ℝ) :
    1 - x t θ ≠ 0 ∧ 0 < ((1 - x t θ)⁻¹).re := by
  have hx : ‖x t θ‖ < 1 := by
    rw [x, Complex.norm_exp, Real.exp_lt_one_iff]
    simp [div_ofNat_re]
    linarith
  have hr : 0 < (1 - x t θ).re := by
    rw [sub_re, one_re]
    exact sub_pos.mpr ((le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt hx))
  have hn : 1 - x t θ ≠ 0 := by intro h; simp [h] at hr
  rw [inv_re]
  exact ⟨hn, div_pos hr (normSq_pos.mpr hn)⟩

/-- The moving torus in the exterior region never meets A = 0. -/
theorem A_ne {p : Point} (hp : p.1 < 0) : A p ≠ 0 := by
  have h₁ : 1 - x₁ p ≠ 0 ∧ 0 < ((1 - x₁ p)⁻¹).re := one_sub_x hp _
  have h₂ : 1 - x₂ p ≠ 0 ∧ 0 < ((1 - x₂ p)⁻¹).re := one_sub_x hp _
  have h₃ : 1 - x₃ p ≠ 0 ∧ 0 < ((1 - x₃ p)⁻¹).re := one_sub_x hp _
  have hs : (1 - x₁ p)⁻¹ + (1 - x₂ p)⁻¹ + (1 - x₃ p)⁻¹ ≠ 0 := by
    intro hs
    have hr := congrArg Complex.re hs
    rw [add_re, add_re, zero_re] at hr
    exact (add_pos (add_pos h₁.2 h₂.2) h₃.2).ne' hr
  have he : A p = (1 - x₁ p) * (1 - x₂ p) * (1 - x₃ p) *
      ((1 - x₁ p)⁻¹ + (1 - x₂ p)⁻¹ + (1 - x₃ p)⁻¹) := by
    unfold A e₁ e₂
    rw [mul_add, mul_add]
    field_simp [h₁.1, h₂.1, h₃.1]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁.1 h₂.1) h₃.1) hs

theorem x_scale (t θ : ℝ) : x t θ = exp ((t : ℂ) / 2) * x 0 θ := by
  simp [x, Complex.exp_add]

private theorem gap (a b : ℂ) (ha : a * conj a = 1) (hb : b * conj b = 1)
    (ha' : a ≠ 0) (hb' : b ≠ 0) : conj (a - b) = -(a - b) / (a * b) := by
  rw [map_sub, eq_div_iff (mul_ne_zero ha' hb')]
  linear_combination b * ha - a * hb

/-- The sign from passing from Δ²/e₃² to the Weyl weight. -/
theorem delta_sign (t : ℝ) (θ : Angles) :
    Δ (t, θ) ^ 2 / e₃ (t, θ) ^ 2 = -((‖Δ (0, θ)‖ ^ 2 : ℝ) : ℂ) := by
  have hs : Δ (t, θ) ^ 2 / e₃ (t, θ) ^ 2 = Δ (0, θ) ^ 2 / e₃ (0, θ) ^ 2 := by
    simp only [Δ, e₃, x₁, x₂, x₃, x_scale t, ← mul_sub]
    field_simp [exp_ne_zero]
  rw [hs, Complex.sq_norm, ← Complex.mul_conj]
  have hx (a : ℝ) : x 0 a * conj (x 0 a) = 1 := by rw [x_conj]; simp
  have hg (a b : ℝ) := gap _ _ (hx a) (hx b) (x_ne _ _) (x_ne _ _)
  simp only [Δ, e₃, x₁, x₂, x₃, map_mul, hg]
  field_simp [x_ne]

end Cue.ZeroLocus
