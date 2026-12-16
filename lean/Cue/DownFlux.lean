import Cue.DownField

/-! Stokes' theorem for the descending field, including the zeros of the
integrand. Multiplication by B²/e₃ changes the existing fifth jet into
the flux density for the lowering certificate. -/

noncomputable section
namespace Cue.DownFlux
open ZeroLocus Angular FieldAlgebra Density Flux Input Torus MeasureTheory DownField Complex

set_option maxHeartbeats 2200000
local notation "qa" => (Poly.denote (Period.a downF))
local notation "qb" => (Poly.denote (Period.b downF))
local notation "qc" => (Poly.denote (Period.c downF))
local notation "qT" => (Poly.denote (Period.T downF))
local notation "qW" => (Poly.denote (Period.W downF))
local notation "qJ" => (Poly.denote (Period.J downF 9))
local notation "qX" => (Poly.denote (Period.X downF Period.B))



def D (p : Point) := B p ^ 2 / e₃ p

theorem B_smooth : ContDiff ℝ 1 B := by
  simp_rw [show B = fun p => evalAt 0 p Period.B.denote from funext fun p => (eval_B 0 p).symm]
  exact smooth_evalAt _ _

theorem D_smooth : ContDiff ℝ 1 D := by
  unfold D
  simp only [div_eq_mul_inv]
  exact (B_smooth.pow 2).mul (smooth_e₃.inv e₃_ne)

def G (k : ℂ) (q : Ring6) (p : Point) := D p * evalAt k p q

theorem G_smooth (k : ℂ) (q : Ring6) : ContDiff ℝ 1 (G k q) :=
  D_smooth.mul (smooth_evalAt _ _)

def Y (k : ℂ) (q : Ring6) (d : ℕ) (m : Fin 3) :=
  field (k-1) 5 1 d m * G k q

def divY (k : ℂ) (q : Ring6) (d : ℕ) (p : Point) :=
  (∑ m : Fin 3, dAngle m (Y k q d m) p) / I

variable {k : ℂ}

theorem smoothY (hk : 3 < (k-1).re) (q : Ring6) (d : ℕ) (m : Fin 3) :
    ContDiff ℝ 1 (Y k q d m) :=
  (field_contDiff hk le_rfl 1 d m).mul (G_smooth _ _)

theorem continuous_divY (hk : 3 < (k-1).re) (q : Ring6) (d : ℕ) :
    Continuous (divY k q d) :=
  (continuous_finset_sum _ fun m _ => dAngle_continuous (smoothY hk q d m) m).div_const _

theorem cancellationY (hk : 3 < (k-1).re) (q : Ring6) (d : ℕ) (t : ℝ) :
    integrate (divY k q d) t = 0 := by
  unfold integrate divY
  rw [integral_div, integral_finset_sum _ (fun m _ => angular_integrable cube_compact
    (dAngle_continuous (smoothY hk q d m) m) t), Finset.sum_eq_zero, zero_div]
  intro m _
  apply periodic_cancellation (smoothY hk q d m)
  intro a b
  have h : coordinates k (circle m t a b (2*Real.pi)) = coordinates k (circle m t a b 0) := by
    funext i
    unfold coordinates
    have hp := x_periodic t 0
    rw [zero_add] at hp
    fin_cases m <;> simp [e₁,e₂,e₃,u,x₁,x₂,x₃,circle,hp]
  have hj := jet_periodic (k-1) 5 1 m t a b 0
  have hp := x_periodic t 0
  rw [zero_add] at hp hj
  simp only [Y, G, field, Pi.mul_apply, hj, evalAt, h]
  fin_cases m <;> simp [D,B,e₁,e₂,e₃,u,root,x₁,x₂,x₃,circle,hp]

theorem divY_eq (hk : 3 < (k-1).re) (q : Ring6) (d : ℕ) (p : Point) :
    divY k q d p = fluxDiv (k-1) 1 d p * G k q p +
      jet (k-1) 5 1 p * V d p (G k q) := by
  simp only [divY, fluxDiv, V, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Y, dAngle, fderiv_mul ((field_contDiff hk le_rfl 1 d m).differentiable_one p)
    ((G_smooth k q).differentiable_one p)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, dAngle, field]
  ring

def divergence (k : ℂ) (p : Point) := divY k qa 0 p + divY k qb 1 p + divY k qc 2 p

theorem product_rule (hk : 3 < (k-1).re) (p : Point) :
    divergence k p = D p * (fieldV k p (jet (k-1) 5 1) +
      jet (k-1) 5 1 p * (evalAt k p qJ - 6 * evalAt k p qb +
        5 * e₁ p * evalAt k p qc - evalAt k p qT)) +
      jet (k-1) 5 1 p * fieldV k p D := by
  obtain ⟨h₀,h₁,h₂⟩ := factors p
  have hg (d : ℕ) (q : Ring6) :
      V d p (G k q) = V d p D * evalAt k p q +
        D p * V d p (fun y => evalAt k y q) :=
    V_mul d (D_smooth.differentiable_one p) ((smooth_evalAt k q).differentiable_one p)
  rw [divergence, divY_eq hk, divY_eq hk, divY_eq hk,
    formula hk, formula hk, formula hk, hg, hg, hg,
    V_eval 0 (by decide) k, V_eval 1 (by decide) k, V_eval 2 (by decide) k,
    h₀, h₁, h₂, fieldV, dir, dir]
  simp only [G, map_one, V_const]
  linear_combination D p * jet (k-1) 5 1 p * DownField.action_sum k p +
    D p * jet (k-1) 5 1 p * e_flux k p

theorem D_field (k : ℂ) (p : Point) :
    fieldV k p D * e₃ p = 2 * B p * evalAt k p qX - B p ^ 2 * evalAt k p qT := by
  have he : (fun p => D p * e₃ p) = fun p => B p * B p :=
    funext fun p => by rw [D, div_mul_cancel₀ _ (e₃_ne p), sq]
  have hh := congrArg (fieldV k p) he
  rw [fieldV, Density.product _ _ _ (D_smooth.differentiable_one p)
    (smooth_e₃.differentiable_one p), Density.product _ _ _ (B_smooth.differentiable_one p)
    (B_smooth.differentiable_one p)] at hh
  change fieldV k p D * e₃ p + D p * fieldV k p e₃ =
    fieldV k p B * B p + B p * fieldV k p B at hh
  rw [field_e,field_B,D,← mul_assoc,div_mul_cancel₀ _ (e₃_ne p)] at hh
  linear_combination hh

theorem integrated (hk : 3 < (k-1).re) (t : ℝ) :
    integrate (divergence k) t = 0 := by
  have h₀ := angular_integrable cube_compact (continuous_divY hk qa 0) t
  have h₁ := angular_integrable cube_compact (continuous_divY hk qb 1) t
  have h₂ := angular_integrable cube_compact (continuous_divY hk qc 2) t
  unfold integrate divergence
  have h01 : Integrable (fun a => divY k qa 0 (t,a) + divY k qb 1 (t,a))
      (volume.restrict cube) := h₀.add h₁
  rw [integral_add h01 h₂, integral_add h₀ h₁]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (cancellationY hk qa 0 t)
    (cancellationY hk qb 1 t)) (cancellationY hk qc 2 t)).trans (by ring)

end Cue.DownFlux
