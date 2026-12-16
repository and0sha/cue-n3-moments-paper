import Cue.ZeroLocus

/-!
# The fixed-root Euler derivative on the parametrized torus

For t = log u the total derivative minus the cycle velocity is
∂ₜ + (i/2) (∂θ₁ + ∂θ₂ + ∂θ₃). This complex linear combination of
real derivatives fixes every xᵢ and sends u to u.
-/
noncomputable section
namespace Cue.Velocity

open Complex ZeroLocus MvPolynomial
open scoped ComplexConjugate

def hold (f : Point → ℂ) (p : Point) :=
  fderiv ℝ f p (1, 0, 0, 0) + I / 2 * fderiv ℝ f p (0, 1, 1, 1)

variable {f g : Point → ℂ} {p : Point}

private theorem dadd (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x => f x + g x) p := hf.add hg

private theorem dmul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x => f x * g x) p := hf.mul hg

theorem add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    hold (fun x => f x + g x) p = hold f p + hold g p := by
  change hold (f + g) p = _
  simp only [hold, fderiv_add hf hg, ContinuousLinearMap.add_apply]
  ring

theorem sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    hold (fun x => f x - g x) p = hold f p - hold g p := by
  change hold (f - g) p = _
  simp only [hold, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]
  ring

theorem mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    hold (fun x => f x * g x) p = hold f p * g p + f p * hold g p := by
  change hold (f * g) p = _
  simp only [hold, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem constant (c : ℂ) (p : Point) : hold (fun _ => c) p = 0 := by
  change hold (Function.const _ c) _ = _
  simp [hold]

theorem hold_u (p : Point) : hold u p = u p := by
  have h := (ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).fst).cexp
  unfold hold
  rw [show fderiv ℝ u p = _ from h.fderiv]
  change u p * (↑(1 : ℝ) : ℂ) + I/2 * (u p * (↑(0 : ℝ) : ℂ)) = _
  simp

private theorem hold_x {θ : Point → ℝ} {θ' : Point →L[ℝ] ℝ}
    (hθ : HasFDerivAt θ θ' p) (h₀ : θ' (1,0,0,0) = 0) (h₁ : θ' (0,1,1,1) = 1) :
    hold (fun y : Point => x y.1 (θ y)) p = 0 := by
  have ht := ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).fst
  have ha := ofRealCLM.hasFDerivAt.comp p hθ
  have h := ((ht.mul_const (2 : ℂ)⁻¹).add (ha.mul_const I)).cexp
  unfold hold x
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun y : Point => exp ((y.1 : ℂ) * 2⁻¹ + (θ y : ℂ)*I)) p = _ from h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h₀, h₁,
    ofRealCLM_apply, ofReal_zero, ofReal_one, smul_eq_mul]
  simp
  ring_nf
  simp [I_sq]

theorem hold_x₁ (p : Point) : hold x₁ p = 0 :=
  hold_x (hasFDerivAt_id (𝕜 := ℝ) p).snd.fst rfl rfl

theorem hold_x₂ (p : Point) : hold x₂ p = 0 :=
  hold_x (hasFDerivAt_id (𝕜 := ℝ) p).snd.snd.fst rfl rfl

theorem hold_x₃ (p : Point) : hold x₃ p = 0 :=
  hold_x (hasFDerivAt_id (𝕜 := ℝ) p).snd.snd.snd rfl rfl

theorem hold_e₁ (p : Point) : hold e₁ p = 0 := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₁
  rw [add (dadd h₁ h₂) h₃, add h₁ h₂, hold_x₁, hold_x₂, hold_x₃]
  ring

theorem hold_e₂ (p : Point) : hold e₂ p = 0 := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₂
  rw [add (dadd (dmul h₁ h₂) (dmul h₁ h₃)) (dmul h₂ h₃),
    add (dmul h₁ h₂) (dmul h₁ h₃), mul h₁ h₂, mul h₁ h₃, mul h₂ h₃,
    hold_x₁, hold_x₂, hold_x₃]
  ring

theorem hold_e₃ (p : Point) : hold e₃ p = 0 := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₃
  rw [mul (dmul h₁ h₂) h₃, mul h₁ h₂, hold_x₁, hold_x₂, hold_x₃]
  ring

theorem hold_var (k : ℂ) (p : Point) (m : Idx) :
    hold (fun y => coordinates k y m) p = u p * evalAt k p (pderiv 5 (X m)) := by
  rw [pderiv_X]
  fin_cases m
  · change hold (fun _ => (1 : ℂ)) p = u p * evalAt k p 0
    rw [constant, map_zero, mul_zero]
  · change hold e₁ p = u p * evalAt k p 0
    rw [hold_e₁, map_zero, mul_zero]
  · change hold e₂ p = u p * evalAt k p 0
    rw [hold_e₂, map_zero, mul_zero]
  · change hold e₃ p = u p * evalAt k p 0
    rw [hold_e₃, map_zero, mul_zero]
  · change hold (fun _ => k) p = u p * evalAt k p 0
    rw [constant, map_zero, mul_zero]
  · change hold u p = u p * evalAt k p 1
    rw [hold_u, map_one, mul_one]

theorem hold_eval (k : ℂ) (p : Point) (q : Ring6) :
    hold (fun y => evalAt k y q) p = u p * evalAt k p (pderiv 5 q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C, map_zero, mul_zero, evalAt, Period.atPoint, eval₂Hom_C, constant]
  | add q r hq hr =>
    have dq := (smooth_evalAt k q).differentiable_one p
    have dr := (smooth_evalAt k r).differentiable_one p
    simp only [map_add, add dq dr, hq, hr, mul_add]
  | mul_X q m hq =>
    have dq := (smooth_evalAt k q).differentiable_one p
    have dx := (smooth_variable k m).differentiable_one p
    have hx (y : Point) : evalAt k y (X m) = coordinates k y m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [pderiv_mul, map_add, map_mul, hx, mul dq dx, hold_var, hq]
    ring

theorem hold_A (p : Point) : hold A p = 0 := by
  rw [← show (fun y => evalAt 0 y Period.A.denote) = A from funext (eval_A 0), hold_eval]
  simp [Period.A, Period.e₀, Period.e₁, Period.e₂, pderiv_X]

theorem hold_B (k : ℂ) (p : Point) :
    hold B p = u p * evalAt k p (pderiv 5 Period.B.denote) := by
  rw [← show (fun y => evalAt k y Period.B.denote) = B from funext (eval_B k), hold_eval]

theorem hold_Δ (p : Point) : hold Δ p = 0 := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  have d₁₂ : DifferentiableAt ℝ (fun y => x₁ y - x₂ y) p := h₁.sub h₂
  have d₁₃ : DifferentiableAt ℝ (fun y => x₁ y - x₃ y) p := h₁.sub h₃
  have d₂₃ : DifferentiableAt ℝ (fun y => x₂ y - x₃ y) p := h₂.sub h₃
  unfold Δ
  rw [mul (dmul d₁₂ d₁₃) d₂₃, mul d₁₂ d₁₃, sub h₁ h₂, sub h₁ h₃, sub h₂ h₃,
    hold_x₁, hold_x₂, hold_x₃]
  ring

private theorem hold_inv (p : Point) (d : ℕ) :
    DifferentiableAt ℝ (fun y => (e₃ y ^ d)⁻¹) p ∧
      hold (fun y => (e₃ y ^ d)⁻¹) p = 0 := by
  have h := (hasDerivAt_zpow (-(d : ℤ)) (e₃ p) (.inl (e₃_ne p))).comp_hasFDerivAt p
    (smooth_e₃.differentiable_one p).hasFDerivAt
  simp only [Function.comp_def, zpow_neg, zpow_natCast] at h
  refine ⟨h.differentiableAt, ?_⟩
  simp only [hold, h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [mul_left_comm (I/2), ← mul_add, show fderiv ℝ e₃ p (1,0,0,0) +
    I / 2 * fderiv ℝ e₃ p (0,1,1,1) = 0 from hold_e₃ p, mul_zero]

theorem hold_conj (p : Point) :
    e₃ p * hold (fun y => conj (A y)) p = hold B p := by
  have dc : DifferentiableAt ℝ (fun y => conj (A y)) p :=
    conjCLE.differentiableAt.comp p (smooth_A.differentiable_one p)
  rw [show B = _ from funext B_conj, mul (smooth_e₃.differentiable_one p) dc,
    hold_e₃, zero_mul, zero_add]

variable {k : ℂ} {j : ℕ}

private theorem order_bound (hk : 3 < k.re) (hj : j ≤ 5) :
    ((0 : ℕ) : ℝ) + j + 1 < 2 * k.re := by
  have hx : (j : ℝ) ≤ 5 := by exact_mod_cast hj
  push_cast
  linarith

private theorem dkernel (hk : 3 < k.re) (hj : j ≤ 5) (p : Point) :
    HasFDerivAt (fun y => kernel k 0 j (A y)) ((D k 0 j (A p)).comp (fderiv ℝ A p)) p :=
  (kernel_hasFDerivAt (order_bound hk hj) _).comp p
    (smooth_A.differentiable_one p).hasFDerivAt

theorem hold_kernel (hk : 3 < k.re) (hj : j ≤ 5) (p : Point) :
    hold (fun y => kernel k 0 j (A y)) p =
      (k - j) * kernel k 0 (j+1) (A p) * hold (fun y => conj (A y)) p := by
  have dc : HasFDerivAt (fun y => conj (A y))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ A p)) p :=
    conjCLE.hasFDerivAt.comp p (smooth_A.differentiable_one p).hasFDerivAt
  have hz := hold_A p
  unfold hold at hz ⊢
  simp only [(dkernel hk hj p).fderiv, dc.fderiv, D, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply]
  linear_combination ((k - (0 : ℕ)) * kernel k (0+1) j (A p)) * hz

private theorem kernel_step (hk : 3 < k.re) (j : ℕ) (z : ℂ) :
    kernel k 0 j z = kernel k 0 (j+1) z * conj z := by
  by_cases hz : z = 0
  · rw [hz, kernel_zero (by linarith : 0 < k.re), kernel_zero (by linarith : 0 < k.re)]
    simp
  have hc : conj z ≠ 0 := by simpa using hz
  simp only [kernel, pow_zero, one_mul, pow_succ]
  field_simp

private theorem polynomial_step (k : ℂ) (j : ℕ) (p : Point) :
    evalAt k p (Period.q 1 Period.k (j+1)).denote =
      B p * hold (fun y => evalAt k y (Period.q 1 Period.k j).denote) p +
        (k - j) * hold B p * evalAt k p (Period.q 1 Period.k j).denote := by
  have hu : evalAt k p Period.u.denote = u p := by
    rw [Period.u, Poly.denote_var, evalAt, Period.atPoint, eval₂Hom_X']; rfl
  have hk : evalAt k p Period.k.denote = k := by
    rw [Period.k, Poly.denote_var, evalAt, Period.atPoint, eval₂Hom_X']; rfl
  rw [Period.q_succ, hold_eval, hold_B k]
  simp only [map_add, map_mul, map_sub, eval_B, hu, hk, map_natCast]

/-- Euler recurrence on the actual torus, including points with A = 0. -/
theorem hold_jet (hk : 3 < k.re) (hj : j ≤ 5) (p : Point) :
    hold (jet k j (Period.q 1 Period.k j).denote) p =
      jet k (j+1) (Period.q 1 Period.k (j+1)).denote p := by
  have hΔ := smooth_Δ.differentiable_one p
  have hq := (smooth_evalAt k (Period.q 1 Period.k j).denote).differentiable_one p
  have hw := (dkernel hk hj p).differentiableAt
  obtain ⟨hi, h0⟩ := hold_inv p (2+j)
  rw [funext (regular_form _ _ _), regular_form, polynomial_step]
  simp only [sq]
  rw [mul (dmul (dmul (dmul hΔ hΔ) hq) hi) hw,
    mul (dmul (dmul hΔ hΔ) hq) hi, mul (dmul hΔ hΔ) hq, mul hΔ hΔ,
    hold_Δ, h0, hold_kernel hk hj, kernel_step hk j (A p), B_conj, ← hold_conj]
  rw [← Nat.add_assoc, pow_succ]
  field_simp [e₃_ne]
  ring

end Cue.Velocity
