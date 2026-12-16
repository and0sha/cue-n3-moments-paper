import Cue.NoZeroOrd

/-! # Pole bounds for the exterior pair and radial coefficients -/
noncomputable section
namespace Cue.NoZeroPole
open Filter Complex EdgeFactors EdgeResidue PrincipalPart Cone
open scoped Topology Real

variable {k : ℂ}

def P (z : ℂ) := cos (2*(π*z))
def R (z : ℂ) := cos (π*z)*sin (3*(π*z))

theorem analytic_P (k : ℂ) : AnalyticAt ℂ P k :=
  (show Differentiable ℂ P by unfold P;fun_prop).analyticAt _

theorem analytic_R (k : ℂ) : AnalyticAt ℂ R k :=
  (show Differentiable ℂ R by unfold R;fun_prop).analyticAt _

theorem pair (hk : -1 < k.re) (_hu : k.re ≤ 0) (_hn : k ≠ 0) :
    Regular k (fun z => cos (2*(π*z))*amplitude false .pair z) := by
  by_cases h : ∀ n : ℕ, w₂ k + n ≠ 0
  · exact ⟨_,(analytic_P k).mul (CrossDen.regular hk h false),EventuallyEq.rfl⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hp := eq_neg_of_add_eq_zero_left hj
  apply NoZeroOrd.remove (f := .pair) hk hp (by norm_num) le_rfl
    (CrossDen.nearby hk hp) (analytic_P k)
  have he : 2*((π:ℂ)*k) = (↑((j:ℤ)-2):ℂ)*π-π/2 := by
    push_cast
    unfold w₂ at hj
    linear_combination -(π:ℂ)*hj
  rw [P,he,cos_sub_pi_div_two,sin_int_mul_pi]

theorem half : Regular CrossHalf.a
    (fun z => (z-CrossHalf.a)*amplitude false .radial z) := by
  have hk : -1 < CrossHalf.a.re := by norm_num [CrossHalf.a]
  have hn : 0 < (root .radial CrossHalf.a).re + ((4:ℕ):ℝ) :=
    by norm_num [CrossHalf.a,root,w₃]
  refine ⟨_,(numerator_k false hk hn).div CrossHalf.analytic CrossHalf.nonzero,?_⟩
  have hs : ∀ᶠ z in 𝓝 CrossHalf.a, 0 < (root .radial z).re + ((4:ℕ):ℝ) :=
    (isOpen_lt continuous_const ((continuous_re.comp
      (diff_root .radial).continuous).add continuous_const)).mem_nhds hn
  filter_upwards [CrossBasic.nearby hk,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hs]
    with z hz hz' h
  rw [amp_eq false hz.1 h (nonzero .radial 4 hz),answer,Pi.div_apply,root,
    CrossHalf.denominator,← mul_div_assoc,mul_div_mul_left _ _ (sub_ne_zero.mpr
      (show z ≠ CrossHalf.a from hz'))]

theorem radial (hk : -1 < k.re) (hu : k.re ≤ 0) (_hn : k ≠ 0) :
    Regular k (fun z => (cos (π*z)*sin (3*(π*z)))*amplitude false .radial z) := by
  by_cases hc : CrossRows.Clean k
  · by_cases h : ∀ n : ℕ, w₃ k + n ≠ 0
    · exact ⟨_,(analytic_R k).mul (CrossRows.regular hk hc h false),EventuallyEq.rfl⟩
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hp := eq_neg_of_add_eq_zero_left hj
    obtain ⟨r,hr,hu',hd⟩ := CrossRows.around hk hc hp
    apply NoZeroOrd.remove (f := .radial) hk hp hr hu' hd (analytic_R k)
    have he : 3*((π:ℂ)*k) = (↑((j:ℤ)-5):ℂ)*π := by
      push_cast
      unfold w₃ at hj
      linear_combination -(π:ℂ)*hj
    rw [R,he,sin_int_mul_pi,mul_zero]
  unfold CrossRows.Clean at hc
  push Not at hc
  obtain ⟨m,hm⟩ := hc
  have h := congrArg Complex.re hm
  norm_num [w₂,w₃] at h
  have h₁ : 1 < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
  have h₂ : m < 3 := by exact_mod_cast (show (m:ℝ) < 3 by linarith)
  have h₃ : m = 2 := by omega
  subst m
  have h₄ : k = CrossHalf.a := by
    unfold CrossHalf.a
    unfold w₂ w₃ at hm
    push_cast at hm
    linear_combination -hm
  subst k
  apply NoZeroOrd.cancel half (analytic_R _)
  rw [R,show (π:ℂ)*CrossHalf.a = -(π/2) by unfold CrossHalf.a;ring,
    cos_neg,cos_pi_div_two,zero_mul]

end Cue.NoZeroPole
