import Cue.IContResult
import Cue.InnerTail

/-! The two endpoint factors of the scaled corner. The angular integral
has its own continuation, since it diverges at the radial face. -/
noncomputable section
namespace Cue.JetInnerAngular

open Complex Set Filter MeasureTheory Cone Mellin Endpoint ResidueTerms
open scoped Topology ContDiff

variable {z k p : ℂ} {j : ℕ}

def angularM (z : ℂ) := (2:ℂ)^(z + 1/2) * beta Gamma z (3/2)

theorem sqrt_eq {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) = (x:ℂ)^(1/2:ℂ) := by
  rw [Real.sqrt_eq_rpow,ofReal_cpow hx]
  norm_num

theorem angular_integral (hz : 0 < z.re) :
    (∫ v : ℝ in Ioo 0 2, (v:ℂ)^(z-1) * (2-(v:ℂ))^(1/2:ℂ)) = angularM z := by
  have h := betaIntegral_scaled z (3/2) (a := 2) (by norm_num)
  rw [ofReal_ofNat,show (3/2:ℂ) - 1 = 1/2 by ring,
    show z+3/2-1 = z+1/2 by ring,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo,← beta_eq_integral hz (by norm_num)] at h
  exact h

theorem power_diff : Differentiable ℂ (fun z : ℂ => (2:ℂ)^(z + 1/2)) :=
  fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl two_ne_zero)

theorem angular_mer : Meromorphic angularM := by
  have hb := beta_meromorphic (f := id) (g := fun _ => 3/2) (by fun_prop) (by fun_prop)
  exact fun z => (power_diff.analyticAt z).meromorphicAt.mul (hb z)

private theorem gamma_at (h : ∀ n : ℕ, z ≠ -n) : AnalyticAt ℂ Gamma z := by
  have ht := (differentiable_one_div_Gamma.analyticAt z).inv
    (inv_ne_zero (Gamma_ne_zero h))
  change AnalyticAt ℂ (Gamma⁻¹)⁻¹ z at ht
  rwa [inv_inv] at ht

theorem angular_at (h : ∀ n : ℕ, z + n ≠ 0) : AnalyticAt ℂ angularM z := by
  have ha : AnalyticAt ℂ Gamma z := gamma_at (fun n e => h n (eq_neg_iff_add_eq_zero.mp e))
  have hr := (differentiable_one_div_Gamma.analyticAt (z+3/2)).comp
    (x := z) (f := fun x : ℂ => x+3/2) (analyticAt_id.add analyticAt_const)
  unfold angularM
  simp only [beta,div_eq_mul_inv]
  exact (power_diff.analyticAt z).mul ((ha.mul analyticAt_const).mul hr)

theorem angular_res (p : ℂ) :
    HasResidue (fun w => angularM (w-p)) p (Real.sqrt 2) := by
  let g := fun w : ℂ => (2:ℂ)^(w-p+1/2) *
    (Gamma (w-p+1) * Gamma (3/2) * (Gamma (w-p+3/2))⁻¹)
  have hd : AnalyticAt ℂ (fun w => w-p) p := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℂ Gamma (p-p+1) := by
    apply gamma_at
    intro n h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr := (differentiable_one_div_Gamma.analyticAt (p-p+3/2)).comp
    (x := p) (f := fun w : ℂ => w-p+3/2) (hd.add analyticAt_const)
  refine ⟨g,((power_diff.analyticAt (p-p)).comp (f := fun w => w-p) hd).mul
    (((ha.comp (f := fun w : ℂ => w-p+1) (hd.add analyticAt_const)).mul
      analyticAt_const).mul hr),?_,?_⟩
  · simp [g,Gamma_one,mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos
      (by norm_num : 0 < (3/2:ℂ).re)),sqrt_eq (by norm_num : (0:ℝ) ≤ 2)]
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : w-p ≠ 0 := sub_ne_zero.mpr hw
  dsimp [g,angularM,beta]
  rw [Gamma_add_one _ hn]
  ring

theorem angular_value (k : ℂ) : angularM (w₃ k - w₂ k) = angularFactor k := by
  unfold angularM angularFactor w₃ w₂
  rw [show -3*k-5-(-2*k-5/2) = -k-5/2 by ring,show -k-5/2+1/2 = -k-2 by ring]

theorem face_A (hk : Nonresonant k) (hp : Face k p)
    (hx : j ≠ 0 ∨ p ≠ w₃ k) (n : ℕ) : 2*(p-w₃ k) + (j:ℂ) + n ≠ 0 := by
  rw [add_assoc,← Nat.cast_add]
  cases he : j+n with
  | zero =>
    have h := hx.resolve_left (by omega)
    simp [sub_ne_zero.mpr h]
  | succ m => exact (Den.radial m).nonzero hk hp

theorem face_B (hk : Nonresonant k) (hp : Face k p)
    (hx : j ≠ 0 ∨ p ≠ w₂ k) (n : ℕ) : p-w₂ k + (j:ℂ) + n ≠ 0 := by
  rw [add_assoc,← Nat.cast_add]
  cases he : j+n with
  | zero =>
    have h := hx.resolve_left (by omega)
    simp [sub_ne_zero.mpr h]
  | succ m => exact (Den.pair m).nonzero hk hp

theorem distinct (hk : Nonresonant k) :
    w₄ k ≠ w₃ k ∧ w₂ k ≠ w₃ k ∧ w₄ k ≠ w₂ k := by
  simpa [sub_ne_zero] using avoid_translates hk 0

end Cue.JetInnerAngular
