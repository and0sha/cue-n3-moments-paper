import Cue.InnerPartition

/-!
# The tail density and continuation of the matched leading term

The equality of densities includes the reciprocal polar Jacobian ξ⁻³.
The continuation uses only values computed inside the common strip.
-/
noncomputable section
namespace Cue.InnerTail

open Set Filter MeasureTheory Mellin InnerFactor InnerCutoff InnerAnalytic InnerPartition
open scoped Topology

theorem scale (i : Bool) (k w : ℂ) {ξ u t a v : ℝ} (hξ : 0 < ξ)
    (hu : 0 ≤ u) (hf : a = 0 ∨ v = 0) :
    (ξ:ℂ)^(w-1) * (ξ:ℂ)^(2*k) * model i k w (u/ξ,t/ξ) =
      (u:ℂ)^(w-1) * ConeBounds.power (sign i) a v 0 ξ u t k := by
  have hn := Complex.ofReal_ne_zero.mpr hξ.ne'
  have he : (ξ:ℂ)^(w-1) * ((u/ξ:ℝ):ℂ)^(w-1) = (u:ℂ)^(w-1) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hξ.le (div_nonneg hu hξ.le),
      ← Complex.ofReal_mul,mul_div_cancel₀ _ hξ.ne']
  have ht : ξ^2 * ((t/ξ)^2 + (6 * Models.side i (u/ξ))^2) =
      ‖ConeBounds.normalized (sign i) a v 0 ξ u t‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [ConeBounds.normalized,ConeBounds.direction,mul_zero,zero_mul,add_zero,
      (TripleCone.tips (sign i) a v).2]
    rcases hf with rfl|rfl <;> cases i <;> simp [Models.side,sign] <;> field_simp <;> ring
  have hr : (ξ:ℂ)^(2*k) = ((ξ^2:ℝ):ℂ)^k := by
    rw [sq,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hξ.le hξ.le,two_mul,
      Complex.cpow_add _ _ hn]
  have h' : (ξ:ℂ)^(2*k) * fibre k (6*Models.side i (u/ξ)) (t/ξ) =
      ConeBounds.power (sign i) a v 0 ξ u t k := by
    rw [hr,fibre,← Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (by positivity),
      ← Complex.ofReal_mul,ht]
    rfl
  simp only [model,scaledKernel]
  rw [← he,← h']
  ring

theorem density (i : Bool) (k w : ℂ) {ξ u t a v : ℝ} (hξ : 0 < ξ)
    (hu : 0 ≤ u) (ht : u^2+t^2=1) (hf : a = 0 ∨ v = 0) :
    tail i k w (u/ξ,t/ξ) / (ξ:ℂ)^3 =
      (ξ:ℂ)^(-Cone.d w k-1) * outer ξ * ((u:ℂ)^(w-1) *
        ConeBounds.power (sign i) a v 0 ξ u t k) := by
  have hn := Complex.ofReal_ne_zero.mpr hξ.ne'
  rw [complement i k w hξ ht,← scale i k w hξ hu hf]
  have h : (ξ:ℂ)^(-Cone.d w k-1) * ((ξ:ℂ)^(w-1) * (ξ:ℂ)^(2*k)) = ((ξ:ℂ)^3)⁻¹ := by
    rw [← Complex.cpow_add _ _ hn,← Complex.cpow_add _ _ hn,
      show -Cone.d w k-1 + (w-1 + 2*k) = -((3:ℕ):ℂ) by unfold Cone.d; ring,
      Complex.cpow_neg,Complex.cpow_natCast]
  rw [div_eq_mul_inv,← h]
  ring

def matched (i : Bool) (b : Z) (k w : ℂ) :=
  coeff bare (sign i) b 0 (k,w) + ∫ z, tail i k w z ∂halfPlane

/-- The analytic curve starts anywhere in the open strip. There is
no condition at its target, where the conclusion is about punctured
germs to allow for poles. -/
theorem continuation (i : Bool) {b : Z} (hb : b ∈ params) (hf : b.1=0 ∨ b.2=0)
    {x y : ℂ → ℂ} (dx : Differentiable ℂ x) (dy : Differentiable ℂ y)
    (hk : -1 < (x 0).re) (hw : 0 < (y 0).re) (ht : (y 0).re < -2*(x 0).re-1) :
    let H := fun z => matched i b (x z) (y z)
    let G := fun z => Models.continued i 6 (x z) (y z)
    Meromorphic G ∧ H =ᶠ[𝓝 0] G ∧
      ∀ F : ℂ → ℂ, Meromorphic F → H =ᶠ[𝓝 0] F → ∀ t : ℂ, F =ᶠ[𝓝[≠] t] G := by
  intro H G
  have hm : Meromorphic G := Models.along_curve i (show (0:ℝ)<6 by norm_num) dx dy
  have cx := Complex.continuous_re.comp dx.continuous
  have cy := Complex.continuous_re.comp dy.continuous
  have e₁ : ∀ᶠ z in 𝓝 0, -1 < (x z).re := (isOpen_lt continuous_const cx).mem_nhds hk
  have e₂ : ∀ᶠ z in 𝓝 0, 0 < (y z).re := (isOpen_lt continuous_const cy).mem_nhds hw
  have e₃ : ∀ᶠ z in 𝓝 0, (y z).re < -2*(x z).re-1 :=
    (isOpen_lt cy ((continuous_const.mul cx).sub continuous_const)).mem_nhds ht
  have he : H =ᶠ[𝓝 0] G := by
    filter_upwards [e₁,e₂,e₃] with z h₁ h₂ h₃
    exact (matching i h₁ h₂ h₃ hb hf).2
  exact ⟨hm,he,fun F hF h t => Connection.continue_eq hF hm (h.symm.trans he) t⟩

theorem arbitrary_target (i : Bool) {b : Z} (hb : b ∈ params) (hf : b.1=0 ∨ b.2=0)
    (k w : ℂ) :
    let x := Models.line (-3/4) k
    let y := Models.line (1/4) w
    let H := fun z => matched i b (x z) (y z)
    let G := fun z => Models.continued i 6 (x z) (y z)
    x 1 = k ∧ y 1 = w ∧ Meromorphic G ∧ H =ᶠ[𝓝 0] G ∧
      ∀ F : ℂ → ℂ, Meromorphic F → H =ᶠ[𝓝 0] F → ∀ t : ℂ, F =ᶠ[𝓝[≠] t] G := by
  intro x y H G
  refine ⟨Models.line_end _ _,Models.line_end _ _,continuation i hb hf (x := x) (y := y) ?_ ?_ ?_ ?_ ?_⟩
  · unfold x Models.line
    fun_prop
  · unfold y Models.line
    fun_prop
  all_goals norm_num [x,y,Models.line]

end Cue.InnerTail
