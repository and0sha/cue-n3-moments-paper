import Cue.AbsoluteRates

/-! # Laurent coefficients at the two crossings of nonconstant modes

Write the coefficient as P / ((z-p) F). The logarithmic derivatives
of P and F give the constant term after the pole has been removed. -/
noncomputable section
namespace Cue.AbsoluteLaurent
open Complex Filter AbsoluteForm AbsoluteValues EdgeFactors CompleteAbsolute AbsoluteRates
open scoped Topology
attribute [local fun_prop] AbsoluteForm.entire

def Head (f : Face) (p d r : ℂ) : Prop :=
  ∃ U : ℂ → ℂ, AnalyticAt ℂ U p ∧ U p = d ∧
    (∀ᶠ z in 𝓝[≠] p, U z = (z-p) * exterior f z) ∧ deriv U p = d*r

theorem ofRates {p d r s t : ℂ} {f : Face} {F : ℂ → ℂ}
    (ha : Differentiable ℂ F) (hn : F p ≠ 0) (he : P f p = d * F p)
    (hp : Rate (P f) p r) (hf : Rate F p s) (hr : r - s = t)
    (hq : ∀ z, Q f z = (z-p)*F z) : Head f p d t := by
  have h := (div_eq_iff hn).mpr he
  refine ⟨fun z => P f z / F z, ((analyticP f).analyticAt p).div (ha.analyticAt p) hn,h,?_,?_⟩
  · filter_upwards [ExteriorContinuation.germs f p,self_mem_nhdsWithin] with z hz hne
    have h' := sub_ne_zero.mpr (show z ≠ p from hne)
    rw [← hz,B,hq,← div_div,← mul_div_assoc,mul_div_cancel₀ _ h']
  · rw [HasDerivAt.deriv (hp.div hf hn),hr]
    exact congrArg (· * t) h

theorem minus (p : ℂ) (h : 0 < (-p).re) :
    Rate (fun z => g (-z)) p (-1 * D (-p)) := dg (hasDerivAt_id' p).neg h

theorem down (p a : ℂ) (h : 0 < (-p-a).re) :
    Rate (fun z => g (-z-a)) p (-1 * D (-p-a)) :=
  dg ((hasDerivAt_id' p).neg.sub_const a) h

theorem times (p a v : ℂ) (h : 0 < (a*p-v).re) :
    Rate (fun z => g (a*z-v)) p (a * D (a*p-v)) := by
  simpa only [mul_one] using dg (((hasDerivAt_id' p).const_mul a).sub_const v) h

theorem up (p a : ℂ) (h : 0 < (p+a).re) :
    Rate (fun z => g (z+a)) p (1 * D (p+a)) :=
  dg ((hasDerivAt_id' p).add_const a) h

def r₄ := log (9/4) - 2*D 4 - D (1/2) + 2*D (7/2) + D 1
def r₃ := log 18 - 2*D 4 - D 3 + D (3/2) + 3*D 7 - D 1
def s₃ := log 18 + D (5/2) - 2*D (3/2) + D 1
def s₂ := log 16 + D (1/2) - D 1

theorem triple : Head .triple (-4) (-b) r₄ := by
  have hp := (((fixed (-4) c₄).mul (simple _ (by norm_num : (9/4:ℂ) ≠ 0))).mul
    (minus _ (by norm_num)).sq).mul (down _ (7/2) (by norm_num))
  have hf := ((times (-4) (-2) (9/2) (by norm_num)).mul (down _ 3 (by norm_num))).neg
  refine ofRates (F := fun z => -F₄ z) (by unfold F₄;fun_prop)
    (neg_ne_zero.mpr nz_four.1) (by simpa using at_four₄) hp hf ?_ ?_
  · norm_num [r₄]; ring
  intro z
  simp only [Q,F₄]
  rw [AbsoluteForm.next (-z-4),show (-z-4:ℂ)+1 = -z-3 by ring]
  ring

theorem radial_left : Head .radial (-4) b r₃ := by
  have hp := (((fixed (-4) c₃).mul (simple _ (by norm_num : (18:ℂ) ≠ 0))).mul
    (minus _ (by norm_num)).sq).mul (down _ 1 (by norm_num))
  have hf := ((down (-4) (5/2) (by norm_num)).mul
    (times _ (-3) 5 (by norm_num))).mul (up _ 5 (by norm_num))
  refine ofRates (F := F₃) (by unfold F₃;fun_prop) nz_four.2 at_four₃ hp hf ?_ ?_
  · norm_num [r₃]; ring
  intro z
  simp only [Q,F₃]
  rw [AbsoluteForm.next (z+4),show (z+4:ℂ)+1 = z+5 by ring]
  ring

theorem radial_right : Head .radial (-5/2) (-c) s₃ := by
  have hp := (((fixed (-5/2) c₃).mul (simple _ (by norm_num : (18:ℂ) ≠ 0))).mul
    (minus _ (by norm_num)).sq).mul (down _ 1 (by norm_num))
  have hf := (((down (-5/2) (3/2) (by norm_num)).mul
    (times _ (-3) 5 (by norm_num))).mul (up _ 4 (by norm_num))).neg
  refine ofRates (F := fun z => -G₃ z) (by unfold G₃;fun_prop)
    (neg_ne_zero.mpr nz_half.1) (by simpa using at_half₃) hp hf ?_ ?_
  · norm_num [s₃]; ring
  intro z
  simp only [Q,G₃]
  rw [AbsoluteForm.next (-z-5/2),show (-z-5/2:ℂ)+1 = -z-3/2 by ring]
  ring

theorem pair : Head .pair (-5/2) c s₂ := by
  have hp := (((fixed (-5/2) c₂).mul (simple _ (by norm_num : (16:ℂ) ≠ 0))).mul
    (minus _ (by norm_num)).sq).mul (up _ 3 (by norm_num))
  have hf := (up (-5/2) (7/2) (by norm_num)).mul (times _ (-2) (5/2) (by norm_num))
  refine ofRates (F := G₂) (by unfold G₂;fun_prop) nz_half.2 at_half₂ hp hf ?_ ?_
  · norm_num [s₂]; ring
  intro z
  simp only [Q,G₂]
  rw [AbsoluteForm.next (z+5/2),show (z+5/2:ℂ)+1 = z+7/2 by ring]
  ring

theorem four : r₃ - r₄ = (Real.log 8:ℂ) - 103/60 := by
  rw [r₃,r₄,d3,d7,d32,d72]
  linear_combination log8

theorem halves : s₂ - s₃ = (Real.log (128/9):ℂ) - 4/3 := by
  rw [s₂,s₃,d52,d32,AbsoluteRates.half]
  linear_combination log128

end Cue.AbsoluteLaurent
