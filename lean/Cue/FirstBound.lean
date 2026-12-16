import Cue.Physical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A global exterior bound after dilation of the three angles
The real parts of all three scaled distances are at least one.
Pair the second elementary symmetric function with the conjugate
product to control every distance. This estimate needs no angular
partition and gives an integrable majorant for Re k < -9/2. -/
noncomputable section
namespace Cue.FirstBound
open Complex ZeroLocus Set Filter
open scoped Real ComplexConjugate Topology

def second (a b c : ℂ) := a*b+a*c+b*c
def gap (a b c : ℂ) := (a-b)*(a-c)*(b-c)

theorem lower {a b c : ℂ} (ha : 1 ≤ a.re) (hb : 1 ≤ b.re) (hc : 1 ≤ c.re) :
    ‖a‖ ≤ ‖second a b c‖ := by
  have h : (second a b c * conj (a*b*c)).re =
      ‖a‖^2*‖b‖^2*c.re + ‖a‖^2*‖c‖^2*b.re + ‖b‖^2*‖c‖^2*a.re := by
    rw [show second a b c * conj (a*b*c) =
          (a*conj a)*(b*conj b)*conj c + (a*conj a)*(c*conj c)*conj b +
          (b*conj b)*(c*conj c)*conj a by simp only [second,map_mul]; ring]
    simp only [mul_conj,← Complex.sq_norm,← ofReal_mul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re]
  have hi := re_le_norm (second a b c * conj (a*b*c))
  rw [h,norm_mul,norm_conj,norm_mul,norm_mul] at hi
  have pa : 0 < ‖a‖ := by linarith [re_le_norm a]
  have pb : 0 < ‖b‖ := by linarith [re_le_norm b]
  have pc : 0 < ‖c‖ := by linarith [re_le_norm c]
  have he : ‖b‖ * ‖c‖ ≤ ‖b‖^2+‖c‖^2 := by nlinarith [sq_nonneg (‖b‖-‖c‖)]
  apply le_of_mul_le_mul_right _ (show 0 < ‖a‖*‖b‖*‖c‖ by positivity)
  apply le_trans _ hi
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ ‖a‖^2*‖b‖^2 by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖a‖^2*‖c‖^2 by positivity),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ ‖b‖^2*‖c‖^2 by positivity),
    show 0 ≤ ‖b‖^2*‖c‖^2 by positivity]

def unit (x : ℝ) := Complex.exp (I * x)
def scaled (h x : ℝ) := ((1:ℂ) + h - unit (h*x)) / h
def frozen (x : ℝ) := (1:ℂ) - I*x
def D (f : ℝ → ℂ) (p : Angles) := second (f p.1) (f p.2.1) (f p.2.2)
def V (f : ℝ → ℂ) (p : Angles) := gap (f p.1) (f p.2.1) (f p.2.2)
def centered := Icc ((-π,-π,-π) : Angles) (π,π,π)
def power (k : ℂ) (f : ℝ → ℂ) (p : Angles) :=
  ((‖D f p‖^2 : ℝ):ℂ)^k * ((‖V f p‖^2 : ℝ):ℂ)

theorem real_scaled {h : ℝ} (hh : 0 < h) (x : ℝ) : 1 ≤ (scaled h x).re := by
  have hu : (unit (h*x)).re ≤ 1 := (re_le_norm _).trans (by simp only [unit,norm_exp,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,Real.exp_zero,le_refl])
  rw [scaled,div_ofReal_re,le_div_iff₀ hh,sub_re,add_re,one_re,ofReal_re]
  linarith

theorem real_frozen (x : ℝ) : 1 ≤ (frozen x).re := by simp [frozen]

theorem distances {f : ℝ → ℂ} (hf : ∀ t, 1 ≤ (f t).re) (p : Angles) :
    1 ≤ ‖D f p‖ ∧ ‖f p.1‖ ≤ ‖D f p‖ ∧ ‖f p.2.1‖ ≤ ‖D f p‖ ∧ ‖f p.2.2‖ ≤ ‖D f p‖ := by
  have h := lower (hf p.1) (hf p.2.1) (hf p.2.2)
  refine ⟨((hf _).trans (re_le_norm _)).trans h,h,?_,?_⟩
  · convert lower (hf p.2.1) (hf p.1) (hf p.2.2) using 2
    simp only [D,second]; ring
  · convert lower (hf p.2.2) (hf p.1) (hf p.2.1) using 2
    simp only [D,second]; ring

theorem vandermonde {f : ℝ → ℂ} (hf : ∀ t, 1 ≤ (f t).re) (p : Angles) :
    ‖V f p‖ ≤ (2 * ‖D f p‖)^3 := by
  obtain ⟨_,ha,hb,hc⟩ := distances hf p
  have h {a b : ℝ} (h1 : ‖f a‖ ≤ ‖D f p‖) (h2 : ‖f b‖ ≤ ‖D f p‖) :
      ‖f a-f b‖ ≤ 2*‖D f p‖ := (norm_sub_le _ _).trans (by linarith)
  rw [V,gap,norm_mul,norm_mul,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (h ha hb) (h ha hc) (norm_nonneg _) (by positivity))
    (h hb hc) (norm_nonneg _) (by positivity)

theorem chord {x h : ℝ} (hh : 0 < h) (hx : |h*x| ≤ π) :
    |x| ≤ π * ‖scaled h x‖ := by
  have hi := Real.mul_abs_le_abs_sin (x := h*x/2) (by
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; linarith)
  have hg : ‖unit (h*x)-1‖ ≤ h * ‖scaled h x‖ + h := by
    have hg := norm_sub_le ((1:ℂ)+h-unit (h*x)) (h:ℂ)
    rw [show (1:ℂ)+h-unit (h*x)-h = 1-unit (h*x) by ring,norm_sub_rev,Complex.norm_of_nonneg hh.le] at hg
    rw [scaled,norm_div,Complex.norm_of_nonneg hh.le,mul_div_cancel₀ _ hh.ne']
    exact hg
  rw [unit,norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hg
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_mul,abs_of_pos hh] at hi
  have h1 := (real_scaled hh x).trans (re_le_norm _)
  have hv : 2 / π * (h*|x|/2) ≤ h * ‖scaled h x‖ := by nlinarith
  field_simp at hv
  exact hv

theorem continuous_power (k : ℂ) {f : ℝ → ℂ} (hf : ∀ t, 1 ≤ (f t).re)
    (h : Continuous f) : Continuous (power k f) := by
  have hd : Continuous (D f) := by unfold D second; fun_prop
  have hv : Continuous (V f) := by unfold V gap; fun_prop
  refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (hv.norm.pow _))
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr
    (pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le (distances hf p).1))))).comp
      (f := fun a => ‖D f a‖^2) (hd.norm.pow _).continuousAt

theorem size {h : ℝ} (hh : 0 < h) {p : Angles} (hp : h • p ∈ centered) :
    (1 + ‖p‖) / (1 + π) ≤ ‖D (scaled h) p‖ := by
  obtain ⟨h₀,ha,hb,hc⟩ := distances (real_scaled hh) p
  have hu : ‖p‖ ≤ π * ‖D (scaled h) p‖ := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    have he (x : ℝ) (hx : -π ≤ h*x) (hx' : h*x ≤ π)
        (he : ‖scaled h x‖ ≤ ‖D (scaled h) p‖) : |x| ≤ π * ‖D (scaled h) p‖ :=
      (chord hh (abs_le.mpr ⟨hx,hx'⟩)).trans (mul_le_mul_of_nonneg_left he Real.pi_pos.le)
    exact max_le (he _ hp.1.1 hp.2.1 ha) (max_le (he _ hp.1.2.1 hp.2.2.1 hb)
      (he _ hp.1.2.2 hp.2.2.2 hc))
  rw [div_le_iff₀ (by positivity : 0 < 1 + π)]
  linarith

def bound (k : ℂ) (p : Angles) := 64 * ((1+‖p‖)/(1+π))^(2*k.re+6)

theorem majorant {k : ℂ} (hk : k.re < -9/2) {h : ℝ} (hh : 0 < h)
    {p : Angles} (hp : h • p ∈ centered) :
    ‖power k (scaled h) p‖ ≤ bound k p := by
  let d := ‖D (scaled h) p‖
  have hd : 0 < d := zero_lt_one.trans_le (distances (real_scaled hh) p).1
  rw [power,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hd 2),
    Complex.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (d^2)^k.re * ((2*d)^3)^2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (vandermonde (real_scaled hh) p) 2)
          (Real.rpow_nonneg (sq_nonneg _) _)
    _ = 64 * d^(2*k.re + 6) := by
        rw [← Real.rpow_natCast_mul hd.le, Real.rpow_add hd,Real.rpow_ofNat]
        norm_num
        ring
    _ ≤ bound k p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (size hh hp) (by linarith)) (by norm_num)

end Cue.FirstBound
