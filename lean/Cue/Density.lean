import Cue.Flux

/-!
Differentiation of the density along a complex linear combination
of the three angular vector fields. All identities hold on A = 0
as well. No division by A or B occurs in the product rule.
-/
noncomputable section
namespace Cue.Density

open ZeroLocus Angular Complex
open scoped ComplexConjugate

def dir (p : Point) (a b c : ℂ) (f : Point → ℂ) :=
  a * V 0 p f + b * V 1 p f + c * V 2 p f

variable {p : Point} {k : ℂ} {f g : Point → ℂ}

theorem product (a b c : ℂ) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dir p a b c (fun y => f y * g y) = dir p a b c f * g p + f p * dir p a b c g := by
  simp only [dir, Flux.product _ hf hg]
  ring

private theorem neg_seven (p : Point) (a b c : ℂ) :
    DifferentiableAt ℝ (fun y => (e₃ y ^ 7)⁻¹) p ∧
    dir p a b c (fun y => (e₃ y ^ 7)⁻¹) =
      -7 * (e₃ p ^ 8)⁻¹ * dir p a b c e₃ := by
  have h := (hasDerivAt_zpow (-7 : ℤ) (e₃ p) (.inl (e₃_ne p))).comp_hasFDerivAt p
    (smooth_e₃.differentiable_one p).hasFDerivAt
  norm_num [Function.comp_def, zpow_neg] at h
  have hm : fderiv ℝ (fun y => (e₃ y ^ 7)⁻¹) p =
      (-(7 * (e₃ p ^ 8)⁻¹)) • fderiv ℝ e₃ p := h.fderiv
  refine ⟨h.differentiableAt, ?_⟩
  have he (d : ℕ) : V d p (fun y => (e₃ y ^ 7)⁻¹) =
      -7 * (e₃ p ^ 8)⁻¹ * V d p e₃ := by
    simp only [V, Torus.dAngle, hm, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  simp only [dir, he]
  ring

private theorem kern_deriv (hk : 3 < k.re) (p : Point) (a b c : ℂ) :
    DifferentiableAt ℝ (fun y => kernel k 0 5 (A y)) p ∧
    dir p a b c (fun y => kernel k 0 5 (A y)) =
      k * kernel k 1 5 (A p) * dir p a b c A +
      (k - 5) * kernel k 0 6 (A p) * dir p a b c (fun y => conj (A y)) := by
  have h : HasFDerivAt (fun y => kernel k 0 5 (A y))
      ((ZeroLocus.D k 0 5 (A p)).comp (fderiv ℝ A p)) p :=
    (kernel_hasFDerivAt (k := k) (i := 0) (j := 5) (by norm_num; linarith) _).comp p
      (smooth_A.differentiable_one p).hasFDerivAt
  have hc : HasFDerivAt (fun y => conj (A y))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ A p)) p :=
    conjCLE.hasFDerivAt.comp p (smooth_A.differentiable_one p).hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  have he (d : ℕ) : V d p (fun y => kernel k 0 5 (A y)) =
      k * kernel k 1 5 (A p) * V d p A +
      (k - 5) * kernel k 0 6 (A p) * V d p (fun y => conj (A y)) := by
    simp only [V, Torus.dAngle, h.fderiv, hc.fderiv, ZeroLocus.D,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_zero, Nat.cast_ofNat, sub_zero,
      show 5+1 = (6:ℕ) by rfl, show 0+1 = (1:ℕ) by rfl]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  simp only [dir, he]
  ring

private theorem steps (hk : 3 < k.re) (z : ℂ) :
    kernel k 1 5 z * z = kernel k 0 5 z ∧
    kernel k 0 6 z * conj z = kernel k 0 5 z := by
  by_cases h : z = 0
  · subst z
    simp only [kernel_zero (by linarith : 0 < k.re), zero_mul, and_self]
  have h' : conj z ≠ 0 := by simpa
  simp only [kernel, pow_zero, pow_one, one_mul]
  constructor <;> field_simp

theorem jet_form (k : ℂ) (j : ℕ) :
    jet k j 1 = fun p => Δ p * Δ p * (e₃ p ^ (2+j))⁻¹ * kernel k 0 j (A p) := by
  funext p
  rw [regular_form, map_one, mul_one, sq]

/-- The logarithmic derivatives of Δ, e₃ and A enter in factored form,
so the assertion has no nonvanishing hypotheses. -/
theorem derivative (hk : 3 < k.re) (p : Point) (a b c L T W : ℂ)
    (hL : dir p a b c Δ = L * Δ p)
    (hT : dir p a b c e₃ = e₃ p * T)
    (hW : dir p a b c A = A p * W) :
    dir p a b c (jet k 5 1) =
      jet k 5 1 p * (2 * L + k * W - (k+2) * T) +
      (k-5) * jet k 6 1 p * dir p a b c B := by
  have dc : DifferentiableAt ℝ (fun y => conj (A y)) p :=
    conjCLE.differentiableAt.comp p (smooth_A.differentiable_one p)
  have hΔ := smooth_Δ.differentiable_one p
  obtain ⟨hi,ei⟩ := neg_seven p a b c
  obtain ⟨hj,ej⟩ := kern_deriv hk p a b c
  obtain ⟨h₁,h₂⟩ := steps hk (A p)
  have he : DifferentiableAt ℝ (fun x => Δ x * Δ x) p := hΔ.mul hΔ
  have he' : DifferentiableAt ℝ (fun x => Δ x * Δ x * (e₃ x ^ 7)⁻¹) p := he.mul hi
  rw [jet_form k 5, jet_form k 6]
  simp only [show 2+5 = (7:ℕ) by rfl, show 2+6 = (8:ℕ) by rfl]
  rw [product a b c he' hj, product a b c he hi, product a b c hΔ hΔ, ei, ej,
    funext B_conj, product a b c (smooth_e₃.differentiable_one p) dc, hL, hT, hW]
  rw [show (e₃ p ^ 7)⁻¹ = (e₃ p ^ 8)⁻¹ * e₃ p by field_simp [e₃_ne p]]
  linear_combination
    Δ p ^ 2 * (e₃ p ^ 8)⁻¹ * e₃ p * k * W * h₁ -
    Δ p ^ 2 * (e₃ p ^ 8)⁻¹ * e₃ p * (k-5) * T * h₂

end Cue.Density
