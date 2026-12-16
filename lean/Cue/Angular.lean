import Cue.Cube
import Cue.FieldAlgebra

/-!
# Angular derivatives and the three root vector fields

Each V is obtained by taking real angular derivatives, multiplied by
the coordinate factors for xᵢ^d ∂/∂xᵢ. No holomorphic extension is needed
for the derivatives of polynomial restrictions on the torus.
-/

noncomputable section
namespace Cue.Angular

open FieldAlgebra ZeroLocus Torus Complex MvPolynomial

def V (d : ℕ) (p : Point) (F : Point → ℂ) :=
  ∑ m : Fin 3, ((root m p)^d / root m p) * dAngle m F p / I

theorem V_add (d : ℕ) {p : Point} {f g : Point → ℂ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    V d p (fun y => f y + g y) = V d p f + V d p g := by
  change V d p (f + g) = _
  simp only [V, dAngle, fderiv_add hf hg, ContinuousLinearMap.add_apply, mul_add,
    add_div, Finset.sum_add_distrib]

theorem V_sub (d : ℕ) {p : Point} {f g : Point → ℂ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    V d p (fun y => f y - g y) = V d p f - V d p g := by
  change V d p (f - g) = _
  simp only [V, dAngle, fderiv_sub hf hg, ContinuousLinearMap.sub_apply, mul_sub,
    sub_div, Finset.sum_sub_distrib]

theorem V_mul (d : ℕ) {p : Point} {f g : Point → ℂ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    V d p (fun y => f y * g y) = V d p f * g p + f p * V d p g := by
  change V d p (f * g) = _
  simp only [V, dAngle, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem V_const (d : ℕ) (p : Point) (c : ℂ) : V d p (fun _ => c) = 0 := by
  change V d p (Function.const _ c) = _
  simp [V, dAngle]

private theorem angle_x (m : Fin 3) (p : Point) {θ : Point → ℝ} {θ' : Point →L[ℝ] ℝ}
    (hθ : HasFDerivAt θ θ' p) : dAngle m (fun y : Point => x y.1 (θ y)) p =
      x p.1 (θ p) * (I * (θ' (angular m) : ℂ)) := by
  have ht := ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).fst
  have ha := ofRealCLM.hasFDerivAt.comp p hθ
  have h := ((ht.mul_const (2 : ℂ)⁻¹).add (ha.mul_const I)).cexp
  unfold dAngle x
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun y : Point => exp ((y.1 : ℂ) * 2⁻¹ + (θ y : ℂ)*I)) p = _ from h.fderiv]
  have hm : (angular m).1 = 0 := by fin_cases m <;> rfl
  simp [hm]

theorem angle_roots (m r : Fin 3) (p : Point) :
    dAngle m (root r) p = if m = r then root r p * I else 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  fin_cases r
  · have e : dAngle m x₁ p = x₁ p * (I * ((angular m).2.1 : ℂ)) :=
      angle_x m p h.fst
    change dAngle m x₁ p = _
    rw [e]
    fin_cases m <;> simp [angular, root]
  · have e : dAngle m x₂ p = x₂ p * (I * ((angular m).2.2.1 : ℂ)) :=
      angle_x m p h.snd.fst
    change dAngle m x₂ p = _
    rw [e]
    fin_cases m <;> simp [angular, root]
  · have e : dAngle m x₃ p = x₃ p * (I * ((angular m).2.2.2 : ℂ)) :=
      angle_x m p h.snd.snd
    change dAngle m x₃ p = _
    rw [e]
    fin_cases m <;> simp [angular, root]

theorem angle_root (m : Fin 3) (p : Point) : dAngle m (root m) p = root m p * I := by
  simp only [angle_roots, if_true]

theorem V_root (d : ℕ) (p : Point) (m : Fin 3) : V d p (root m) = root m p ^ d := by
  have h : root m p ≠ 0 := by fin_cases m <;> exact x_ne _ _
  unfold V
  rw [Finset.sum_eq_single m]
  · rw [angle_root]
    field_simp [Complex.I_ne_zero]
  · intro r _ hr
    simp [angle_roots, hr]
  · simp

theorem V_u (d : ℕ) (p : Point) : V d p u = 0 := by
  have h := (ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).fst).cexp
  unfold V
  apply Finset.sum_eq_zero
  intro m _
  have hm : (angular m).1 = 0 := by fin_cases m <;> rfl
  unfold dAngle
  rw [show fderiv ℝ u p = _ from h.fderiv]
  simp [hm]

private theorem dadd {f g : Point → ℂ} {p : Point} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) : DifferentiableAt ℝ (fun x => f x + g x) p := hf.add hg

private theorem dmul {f g : Point → ℂ} {p : Point} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) : DifferentiableAt ℝ (fun x => f x * g x) p := hf.mul hg

private theorem V_x₁ (d : ℕ) (p : Point) : V d p x₁ = x₁ p ^ d := V_root d p 0
private theorem V_x₂ (d : ℕ) (p : Point) : V d p x₂ = x₂ p ^ d := V_root d p 1
private theorem V_x₃ (d : ℕ) (p : Point) : V d p x₃ = x₃ p ^ d := V_root d p 2

theorem V_e₁ (p : Point) : V 0 p e₁ = 3 ∧ V 1 p e₁ = e₁ p ∧
    V 2 p e₁ = e₁ p ^ 2 - 2 * e₂ p := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₁ e₂
  simp only [V_add _ (dadd h₁ h₂) h₃, V_add _ h₁ h₂, V_x₁, V_x₂, V_x₃]
  exact ⟨by ring, by ring, by ring⟩

theorem V_e₂ (p : Point) : V 0 p e₂ = 2 * e₁ p ∧ V 1 p e₂ = 2 * e₂ p ∧
    V 2 p e₂ = e₁ p * e₂ p - 3 * e₃ p := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₁ e₂ e₃
  simp only [V_add _ (dadd (dmul h₁ h₂) (dmul h₁ h₃)) (dmul h₂ h₃),
    V_add _ (dmul h₁ h₂) (dmul h₁ h₃), V_mul _ h₁ h₂, V_mul _ h₁ h₃, V_mul _ h₂ h₃,
    V_x₁, V_x₂, V_x₃]
  exact ⟨by ring, by ring, by ring⟩

theorem V_e₃ (p : Point) : V 0 p e₃ = e₂ p ∧ V 1 p e₃ = 3 * e₃ p ∧
    V 2 p e₃ = e₁ p * e₃ p := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  unfold e₁ e₂ e₃
  simp only [V_mul _ (dmul h₁ h₂) h₃, V_mul _ h₁ h₂, V_x₁, V_x₂, V_x₃]
  exact ⟨by ring, by ring, by ring⟩

theorem V_delta (p : Point) : V 0 p Δ = 0 ∧ V 1 p Δ = 3 * Δ p ∧
    V 2 p Δ = 2 * e₁ p * Δ p := by
  have h₁ := smooth_x₁.differentiable_one p
  have h₂ := smooth_x₂.differentiable_one p
  have h₃ := smooth_x₃.differentiable_one p
  have d₁₂ : DifferentiableAt ℝ (fun y => x₁ y - x₂ y) p := h₁.sub h₂
  have d₁₃ : DifferentiableAt ℝ (fun y => x₁ y - x₃ y) p := h₁.sub h₃
  have d₂₃ : DifferentiableAt ℝ (fun y => x₂ y - x₃ y) p := h₂.sub h₃
  unfold Δ e₁
  simp only [V_mul _ (dmul d₁₂ d₁₃) d₂₃, V_mul _ d₁₂ d₁₃,
    V_sub _ h₁ h₂, V_sub _ h₁ h₃, V_sub _ h₂ h₃, V_x₁, V_x₂, V_x₃]
  exact ⟨by ring, by ring, by ring⟩

theorem V_var (d : ℕ) (hd : d ≤ 2) (k : ℂ) (p : Point) (m : Idx) :
    V d p (fun y => coordinates k y m) = shift d p m := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  fin_cases m
  · change V d p (fun _ => (1 : ℂ)) = _
    rw [V_const]
    rcases hd' with rfl|rfl|rfl <;> rfl
  · change V d p e₁ = _
    rcases hd' with rfl|rfl|rfl
    · exact (V_e₁ p).1
    · exact (V_e₁ p).2.1
    · exact (V_e₁ p).2.2
  · change V d p e₂ = _
    rcases hd' with rfl|rfl|rfl
    · exact (V_e₂ p).1
    · exact (V_e₂ p).2.1
    · exact (V_e₂ p).2.2
  · change V d p e₃ = _
    rcases hd' with rfl|rfl|rfl
    · exact (V_e₃ p).1
    · exact (V_e₃ p).2.1
    · exact (V_e₃ p).2.2
  · change V d p (fun _ => k) = _
    rw [V_const]
    rcases hd' with rfl|rfl|rfl <;> rfl
  · change V d p u = _
    rw [V_u]
    rcases hd' with rfl|rfl|rfl <;> rfl

private theorem act_var (d : ℕ) (k : ℂ) (p : Point) (m : Idx) :
    action d k p (X m) = shift d p m := by
  unfold action
  rw [Finset.sum_eq_single m]
  · rw [pderiv_X, Pi.single_eq_same, map_one, mul_one]
  · intro i _ h
    rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm h), map_zero, mul_zero]
  · simp

private theorem act_add (d : ℕ) (k : ℂ) (p : Point) (q r : Ring6) :
    action d k p (q + r) = action d k p q + action d k p r := by
  simp only [action, map_add, mul_add, Finset.sum_add_distrib]

private theorem act_mul (d : ℕ) (k : ℂ) (p : Point) (q r : Ring6) :
    action d k p (q * r) = action d k p q * evalAt k p r + evalAt k p q * action d k p r := by
  simp only [action, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The angular fields differentiate the restrictions of all polynomial
expressions according to their induced velocities in symmetric coordinates. -/
theorem V_eval (d : ℕ) (hd : d ≤ 2) (k : ℂ) (p : Point) (q : Ring6) :
    V d p (fun y => evalAt k y q) = action d k p q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [action, pderiv_C, map_zero, mul_zero, evalAt, Period.atPoint, eval₂Hom_C,
      V_const, Finset.sum_const_zero]
  | add q r hq hr =>
    have dq := (smooth_evalAt k q).differentiable_one p
    have dr := (smooth_evalAt k r).differentiable_one p
    simp only [map_add, V_add d dq dr, hq, hr, act_add]
  | mul_X q m hq =>
    have dq := (smooth_evalAt k q).differentiable_one p
    have dx := (smooth_variable k m).differentiable_one p
    have hx (y : Point) : evalAt k y (X m) = coordinates k y m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [act_mul, map_mul, hx, V_mul d dq dx, V_var d hd, hq, act_var]

end Cue.Angular
