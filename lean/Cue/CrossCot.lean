import Cue.CrossMoving
import Cue.CrossDen

/-! # The cotangent interpolation on the pair line -/
noncomputable section
namespace Cue.CrossCot
open Complex Filter PrincipalPart EdgeFactors Cone EdgeResidue
open scoped Real Topology

variable {k : ℂ} {j : ℕ}

def param (w : ℂ) := -(w + 5/2)/2
def E (w : ℂ) := -cot (π * param w)

theorem inverse (k : ℂ) : param (w₂ k) = k := by unfold param w₂;ring

theorem parity (j : ℕ) :
    -cos (π * param (-↑j)) = (-1:ℂ)^j * sin (π * param (-↑j)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,neg_zero,
      show (π:ℂ) * param 0 = -(π:ℂ)/4 - π by unfold param;ring,
      Complex.cos_sub_pi,Complex.sin_sub_pi,neg_div,cos_neg,sin_neg]
    have h := cos_pi_div_two_sub ((π:ℂ)/4)
    rw [show (π:ℂ)/2 - (π:ℂ)/4 = (π:ℂ)/4 by ring] at h
    simp [h]
  | succ j ih =>
    rw [show (π:ℂ) * param (-↑(j+1)) = (π:ℂ) * param (-↑j) + π/2 by
      unfold param;push_cast;ring,cos_add_pi_div_two,sin_add_pi_div_two,pow_succ]
    have h : ((-1:ℂ)^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
    linear_combination -(-1:ℂ)^j * ih - sin (π * param (-↑j)) * h

theorem sine (j : ℕ) : sin (π * param (-↑j)) ≠ 0 := by
  intro h
  have h' := parity j
  rw [h,mul_zero,neg_eq_zero] at h'
  have ht := sin_sq_add_cos_sq (π * param (-↑j))
  norm_num [h,h'] at ht

theorem analytic (j : ℕ) : AnalyticAt ℂ E (-↑j) := by
  have h : Differentiable ℂ (fun w => (π:ℂ) * param w) := by unfold param;fun_prop
  unfold E
  simp_rw [cot_eq_cos_div_sin]
  exact ((analyticAt_cos.comp (h.analyticAt _)).div (analyticAt_sin.comp (h.analyticAt _)) (sine j)).neg

theorem value (j : ℕ) : E (-↑j) = (-1:ℂ)^j := by
  rw [E,cot_eq_cos_div_sin,← neg_div]
  exact (div_eq_iff (sine j)).mpr (parity j)

theorem remove (hk : -1 < k.re) (hp : w₂ k = -↑j) :
    Regular k (fun z => amplitude true .pair z - (-cot (π*z))*amplitude false .pair z) := by
  have h := CrossMoving.remove (f := .pair) hk hp (analytic j) (value j) (by norm_num) le_rfl
    (CrossDen.nearby hk hp)
  unfold CrossMoving.defect at h
  simpa only [root,E,inverse] using h

end Cue.CrossCot
