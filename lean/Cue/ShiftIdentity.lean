import Cue.DescentData
import Cue.WeakShift
import Cue.Glue

/-!
# A Bernstein relation for the Weyl integral

The multiplier cancels the apparent and critical radius factors
before integration by parts. Only the scalar beta(k) occurs in the
recursion. No division by a function vanishing at a wall is needed.
-/
noncomputable section
namespace Cue.ShiftIdentity

set_option maxHeartbeats 350000

open DescentData DualPoly WeakShift ShiftTests Lowering TestFamily WeakParts DownField Input
open scoped Topology ContDiff

variable {a c : ℝ} {φ : ℝ → ℂ} {k : ℂ}

def constant (k : ℂ) : ℂ := -4 * k^2 * (2*k+7)
def beta (k : ℂ) := (9:ℂ) * dm k * constant k * coeff k b 0

theorem beta_entire : Differentiable ℂ beta := by
  apply Differentiable.mul _ ((Good.coefficient b).parameter 0)
  unfold dm constant
  fun_prop

theorem beta_ne : beta 5 ≠ 0 := by
  exact mul_ne_zero (by norm_num [dm,constant]) at_five

theorem den_eq (k : ℂ) (t : ℝ) :
    coeff k dn[0]! t = constant k * Complex.exp t ^ 2 * coeff k d t := by
  simp only [coeff, denominator, den,
    Poly.denote_mul, Poly.denote_pow, Poly.denote_add, Poly.denote_neg, Period.nat_4, Period.nat_2, Poly.denote_ofNat 7,
    Period.k, Period.u, Poly.denote_var, map_add, map_mul, map_neg, map_pow,
    map_ofNat, Period.atPoint, MvPolynomial.eval₂Hom_X', constant]
  simp [Gauge.coordinates]

def aux (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) := coeff k Y t * φ t
def testL (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) := coeff k r t * aux k φ t

def residual (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) :=
  coeff k Z t * φ t - ∑ j ∈ Finset.range 7, coeff k (DescentData.Q j) t *
      iteratedDeriv j (aux k φ) t

def testD (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) :=
  (Complex.exp t ^ 2)⁻¹ * residual k φ t

theorem eliminate (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    coeff k b 0 * φ t =
      adjoint (testL k φ) (k-1) t + coeff k d t * residual k φ t := by
  have he := congrArg (fun q => Period.atPoint (Gauge.coordinates k (Complex.exp t)) q) bezout
  change coeff k (column r 0 * Y + d * Z) t = coeff k b t at he
  rw [coeff_add, coeff_mul, coeff_mul, scalar] at he
  have hh : ContDiff ℝ ∞ (aux k φ) := (smooth k Y).mul hφ
  have hc (i : ℕ) (hi : i ∈ Finset.range 7) :
      coeff k (column r i) t * iteratedDeriv i (aux k φ) t =
      (if i = 0 then coeff k (column r 0) t * aux k φ t else 0) +
      coeff k d t * (coeff k (DescentData.Q i) t * iteratedDeriv i (aux k φ) t) := by
    by_cases h : i = 0
    · subst i
      simp [DescentData.Q,coeff,Period.nat_0]
    · rw [if_neg h,zero_add,← mul_assoc,← coeff_mul]
      unfold coeff
      rw [cols i hi h]
  unfold testL
  rw [WeakShift.transpose k r hh, Finset.sum_congr rfl hc,
    Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by decide : 0 < 7)),
    ← Finset.mul_sum, residual, ← he]
  unfold aux
  ring

theorem combined (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    constant k * (coeff k b 0 * φ t) =
    constant k * adjoint (testL k φ) (k-1) t + coeff k dn[0]! t * testD k φ t := by
  rw [eliminate k hφ, den_eq, testD]
  field_simp [Complex.exp_ne_zero]

variable {F : ℂ → ℝ → ℂ}

theorem goodL (h : Ready a c F) : Ready a c (fun k => testL k (F k)) :=
  (h.mul (.coefficient Y)).mul (.coefficient r)

theorem goodD (h : Ready a c F) : Ready a c (fun k => testD k (F k)) := by
  have hx : ContDiff ℝ ∞ (fun t : ℝ => (Complex.exp t ^ 2)⁻¹) :=
    ((Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).pow 2).inv
      (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))
  have ha : Ready a c (fun k => aux k (F k)) := h.mul (.coefficient Y)
  exact ((h.mul (.coefficient Z)).sub (Ready.sum 7
    (f := fun i k t => coeff k (DescentData.Q i) t * iteratedDeriv i (aux k (F k)) t)
    fun i => (ha.iter i).mul (.coefficient _))).mul (.rad hx)

def next (F : ℂ → ℝ → ℂ) (k : ℂ) (t : ℝ) :=
  dm k * upTest k (testD k (F (k-1))) t

theorem goodNext (h : Ready a c F) : Ready a c (next F) := by
  have hd := goodD h.down
  have hm : Differentiable ℂ dm := by unfold dm; fun_prop
  exact (Ready.sum 6 (f := fun i k t => (-1:ℂ)^i *
    iteratedDeriv i (fun x => coeff k dn.tail[i]! x * testD k (F (k-1)) x) t)
    fun i => (((hd.mul (.coefficient _)).iter i).mul (.rad contDiff_const))).mul (.par hm)

def pair (a c : ℝ) (F : ℂ → ℝ → ℂ) (k : ℂ) :=
  ∫ t in a..c, raw k t * F k t

private theorem split_integral {f g h v ψ : ℝ → ℂ} {d e : ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hv : ∀ t, d * (e * ψ t) = d * g t + h t * v t)
    (hv' : Continuous v) (hz : (∫ t in a..c, f t * g t) = 0) :
    (∫ t in a..c, f t * (h t * v t)) = d * (e * ∫ t in a..c, f t * ψ t) := by
  have he : (∫ t in a..c, f t * (d * (e * ψ t))) =
      ∫ t in a..c, f t * (h t * v t) := by
    simp_rw [hv, mul_add]
    have h₁ : IntervalIntegrable (fun t => f t * (d * g t)) MeasureTheory.volume a c :=
      (hf.mul ((continuous_const (y := d)).mul hg)).intervalIntegrable a c
    have h₂ : IntervalIntegrable (fun t => f t * (h t * v t)) MeasureTheory.volume a c :=
      (hf.mul (hh.mul hv')).intervalIntegrable a c
    rw [intervalIntegral.integral_add h₁ h₂]
    simp_rw [mul_left_comm (f _) d]
    rw [intervalIntegral.integral_const_mul, hz, mul_zero, zero_add]
  simp_rw [mul_left_comm (f _) d, mul_left_comm (f _) e] at he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact he.symm

private theorem bundle {f g h v ψ p u : ℝ → ℂ} {d e m : ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hv : ∀ t, d * (e * ψ t) = d * g t + h t * v t)
    (hv' : Continuous v) (hz : (∫ t in a..c, f t * g t) = 0)
    (hs : 9 * m * (∫ t in a..c, f t * (h t * v t)) = m * ∫ t in a..c, p t * u t) :
    9 * m * d * e * (∫ t in a..c, f t * ψ t) = ∫ t in a..c, p t * (m * u t) := by
  rw [split_integral hf hg hh hv hv' hz] at hs
  simp_rw [mul_left_comm (p _) m]
  rw [intervalIntegral.integral_const_mul]
  simpa only [mul_assoc] using hs

private theorem zero (hac : a ≤ c) (h : Test a c φ) (hk : 3 < (k-1).re) :
    (∫ t in a..c, raw (k-1) t * adjoint φ (k-1) t) = 0 :=
  weak_adjoint (k-1) hac (Torus.weight_integral_contDiff hk) h.1 h.2.1 h.2.2
    (fun t _ => Equation.ode _ hk t)

private theorem slice (G : ℂ → ℝ → ℂ)
    (h : Continuous (fun p : ℂ × ℝ => G p.1 p.2)) (z : ℂ) :
    Continuous (G z) :=
  h.comp ((continuous_const (y := z)).prodMk continuous_id)

private theorem adj_cont (h : ContDiff ℝ ∞ φ) (z : ℂ) :
    Continuous (adjoint φ z) :=
  slice (adjoint φ) (adjoint_continuous h) z

private theorem link (hac : a ≤ c) (hk : 3 < (k-1).re) (ψ v g : ℝ → ℂ)
    (hv : Test a c v) (hg : Test a c g) (d e : ℂ)
    (h : ∀ t, d * (e * ψ t) = d * adjoint g (k-1) t + coeff k dn[0]! t * v t) :
    (9:ℂ) * dm k * d * e * (∫ t in a..c, raw (k-1) t * ψ t) =
      ∫ t in a..c, raw k t * (dm k * upTest k v t) :=
  bundle (a := a) (c := c) (f := raw (k-1)) (ψ := ψ) (m := dm k)
    (p := raw k) (u := upTest k v) (d := d) (e := e)
    (h := coeff k dn[0]!) (v := v) (g := adjoint g (k-1))
    (Torus.weight_integral_contDiff hk).continuous (adj_cont hg.1 _) (smooth k dn[0]!).continuous
    h hv.1.continuous (zero hac hg hk) (weak hk hv)

theorem descent (hac : a ≤ c) (h : Ready a c F) (hk : 3 < (k-1).re) :
    beta k * pair a c F (k-1) = pair a c (next F) k := by
  unfold beta pair next
  exact link hac hk (F (k-1)) (testD k (F (k-1))) (testL k (F (k-1)))
    ((goodD h.down).2 k) ((goodL h.down).2 k) (constant k) (coeff k b 0)
    (combined k (h.2 (k-1)).1)

abbrev Tests (a c : ℝ) := {F // Ready a c F}
def initial (f : Tests a c) := pair a c f.val
def step (f : Tests a c) : Tests a c := ⟨next f.val,goodNext f.property⟩

theorem analytic (hac : a ≤ c) (f : Tests a c) (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (initial f) z := Equation.weak_analytic hac f.property.1.joint f.property.1.parameter hz

theorem recurrence (hac : a ≤ c) (f : Tests a c) (z : ℂ) (hz : 3 < z.re) :
    beta (z+1) * initial f z = initial (step f) (z+1) := by
  simpa only [add_sub_cancel_right, initial, step] using
    descent (k := z+1) hac f.property (by simpa only [add_sub_cancel_right])

end Cue.ShiftIdentity
