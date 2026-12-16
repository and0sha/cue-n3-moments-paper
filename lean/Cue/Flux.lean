import Cue.Angular

/-!
Pullback of the divergence to the angular cube. We divide each
angular derivative by i to obtain the corresponding root derivative.
All differentiations here take place in the four real coordinates.
-/
noncomputable section
namespace Cue.Flux

open ZeroLocus Torus Angular Complex MeasureTheory

variable {p : Point} {f g : Point → ℂ} {k : ℂ}

theorem product (d : ℕ) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    V d p (fun y => f y * g y) = V d p f * g p + f p * V d p g := by
  change V d p (f * g) = _
  simp only [V, dAngle, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem root_diff (m : Fin 3) (p : Point) : DifferentiableAt ℝ (root m) p := by
  fin_cases m
  · exact smooth_x₁.differentiable_one p
  · exact smooth_x₂.differentiable_one p
  · exact smooth_x₃.differentiable_one p

private theorem root_ne (m : Fin 3) (p : Point) : root m p ≠ 0 := by
  fin_cases m <;> exact x_ne _ _

def logFactor (d : ℕ) (p : Point) (m : Fin 3) : ℂ :=
  ((d : ℂ)-1) * ((root m p)^d / root m p)

private theorem component (hf : DifferentiableAt ℝ f p) (m : Fin 3) (d : ℕ) :
    dAngle m (fun y => f y * (root m y)^d / root m y) p / I =
      ((root m p)^d / root m p) * dAngle m f p / I + f p * logFactor d p m := by
  have hn := root_ne m p
  have hd := (root_diff m p).hasFDerivAt
  have hd' := (hasDerivAt_zpow ((d:ℤ)-1) (root m p) (.inl hn)).comp_hasFDerivAt p hd
  have he : (fun y => f y * (root m y)^d / root m y) =
      f * ((fun x : ℂ => x ^ ((d:ℤ) - 1)) ∘ root m) := by
    funext y
    simp only [Pi.mul_apply, Function.comp_apply, zpow_sub₀ (root_ne m y), zpow_natCast, zpow_one,
      mul_div_assoc]
  have hx := angle_root m p
  unfold dAngle at hx ⊢
  rw [he, fderiv_mul hf hd'.differentiableAt, hd'.fderiv]
  simp only [logFactor, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Function.comp_apply, hx, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    zpow_sub₀ hn, zpow_natCast, zpow_one]
  field_simp [I_ne_zero]
  ring

/-- Divergence of the contraction on the parametrized cube. -/
def fluxDiv (k : ℂ) (q : Ring6) (d : ℕ) (p : Point) :=
  (∑ m : Fin 3, dAngle m (field k 5 q d m) p) / I

theorem jet_diff (hk : 3 < k.re) (q : Ring6) (p : Point) :
    DifferentiableAt ℝ (jet k 5 q) p :=
  (jet_contDiff hk (j := 5) (by decide) q).differentiable (by decide) p

theorem jet_product (k : ℂ) (q : Ring6) :
    jet k 5 q = fun y => jet k 5 1 y * evalAt k y q := by
  funext y
  simp only [jet, map_one, mul_one]
  ring

theorem formula (hk : 3 < k.re) (q : Ring6) (d : ℕ) (p : Point) :
    fluxDiv k q d p =
      V d p (jet k 5 1) * evalAt k p q +
      jet k 5 1 p * (V d p (fun y => evalAt k y q) + evalAt k p q * ∑ m, logFactor d p m) := by
  have he : fluxDiv k q d p = V d p (jet k 5 q) +
      jet k 5 q p * ∑ m, logFactor d p m := by
    rw [fluxDiv, Finset.sum_div, V, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => component (jet_diff hk q p) m d)
  rw [he, jet_product k q, product _ (jet_diff hk 1 p) ((smooth_evalAt k q).differentiable_one p)]
  ring

theorem factors (p : Point) :
    (∑ m, logFactor 0 p m) = -e₂ p / e₃ p ∧
    (∑ m, logFactor 1 p m) = 0 ∧
    (∑ m, logFactor 2 p m) = e₁ p := by
  have h₁ : x₁ p ≠ 0 := x_ne _ _
  have h₂ : x₂ p ≠ 0 := x_ne _ _
  have h₃ : x₃ p ≠ 0 := x_ne _ _
  simp only [Fin.sum_univ_three, logFactor, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show root 0 = x₁ by rfl, show root 1 = x₂ by rfl, show root 2 = x₃ by rfl, e₁, e₂, e₃]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem continuous (hk : 3 < k.re) (q : Ring6) (d : ℕ) :
    Continuous (fluxDiv k q d) :=
  (continuous_finset_sum _ fun m _ =>
    dAngle_continuous (field_contDiff hk le_rfl q d m) m).div_const _

theorem cancellation (hk : 3 < k.re) (q : Ring6) (d : ℕ) (t : ℝ) :
    integrate (fluxDiv k q d) t = 0 := by
  unfold integrate fluxDiv
  rw [integral_div, show (∫ a in cube, ∑ m : Fin 3, dAngle m (field k 5 q d m) (t,a)) = 0
    from flux_sum_cancellation hk le_rfl q d t, zero_div]

end Cue.Flux
