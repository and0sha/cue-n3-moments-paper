import Cue.Density
import Cue.FieldBridge

/-!
The divergence identity and Stokes step of Theorem 3.1.
The computation is pointwise on the entire parametrized cube,
including the sets A = 0 and Δ = 0.
-/

noncomputable section
namespace Cue.Stokes
open ZeroLocus Angular FieldAlgebra FieldBridge Density Flux Input Torus MeasureTheory

set_option maxHeartbeats 1600000

local notation "qa" => (Poly.denote (Period.a mainF))
local notation "qb" => (Poly.denote (Period.b mainF))
local notation "qc" => (Poly.denote (Period.c mainF))
local notation "qT" => (Poly.denote (Period.T mainF))
local notation "qW" => (Poly.denote (Period.W mainF))
local notation "qJ" => (Poly.denote (Period.J mainF 9))
local notation "qX" => (Poly.denote (Period.X mainF Period.B))

def fieldV (k : ℂ) (p : Point) :=
  dir p (evalAt k p qa) (evalAt k p qb) (evalAt k p qc)

def divergence (k : ℂ) (p : Point) :=
  fluxDiv k qa 0 p + fluxDiv k qb 1 p + fluxDiv k qc 2 p

theorem field_A (k : ℂ) (p : Point) :
    fieldV k p A = A p * (evalAt k p qW + e₁ p * evalAt k p qc) := by
  have h := action_X_A k p
  rw [tangent_eq, eval_A] at h
  rw [fieldV, dir]
  have he (d : ℕ) (hd : d ≤ 2) : V d p A = action d k p Period.A.denote := by
    simpa only [eval_A] using V_eval d hd k p Period.A.denote
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), h]
  ring

theorem field_B (k : ℂ) (p : Point) :
    fieldV k p B = evalAt k p qX + evalAt k p qc * e₁ p * B p := by
  have h := action_X_B k p
  rw [eval_B] at h
  rw [fieldV, dir]
  have he (d : ℕ) (hd : d ≤ 2) : V d p B = action d k p Period.B.denote := by
    simpa only [eval_B] using V_eval d hd k p Period.B.denote
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), h]

theorem field_delta (k : ℂ) (p : Point) :
    fieldV k p Δ = (3 * evalAt k p qb + 2 * e₁ p * evalAt k p qc) * Δ p := by
  obtain ⟨h₀,h₁,h₂⟩ := V_delta p
  rw [fieldV, dir, h₀, h₁, h₂]
  ring

theorem field_e (k : ℂ) (p : Point) :
    fieldV k p e₃ = e₃ p * (evalAt k p qT + 2 * e₁ p * evalAt k p qc) := by
  obtain ⟨h₀,h₁,h₂⟩ := V_e₃ p
  rw [fieldV, dir, h₀, h₁, h₂, trace_eq]

theorem e_flux (k : ℂ) (p : Point) :
    evalAt k p qa * (-e₂ p / e₃ p) + evalAt k p qc * e₁ p =
      3 * evalAt k p qb - evalAt k p qT := by
  field_simp [e₃_ne p]
  linear_combination -(trace_eq k p)

variable {k : ℂ}

theorem product_rule (hk : 3 < k.re) (p : Point) :
    divergence k p = fieldV k p (jet k 5 1) +
      jet k 5 1 p * (evalAt k p qJ - 6 * evalAt k p qb +
        5 * e₁ p * evalAt k p qc - evalAt k p qT) := by
  obtain ⟨h₀,h₁,h₂⟩ := factors p
  rw [divergence, formula hk, formula hk, formula hk,
    V_eval 0 (by decide), V_eval 1 (by decide), V_eval 2 (by decide),
    h₀, h₁, h₂, fieldV, dir]
  linear_combination jet k 5 1 p * action_sum k p + jet k 5 1 p * e_flux k p

theorem cancel_B (_hk : 3 < k.re) (p : Point) : jet k 5 1 p = jet k 6 1 p * B p := by
  by_cases hb : B p = 0
  · simp [jet, hb]
  · simp only [jet, map_one, mul_one]
    field_simp

/-- Exact divergence before integration, with the very polynomials
encoded in certificate.json and operator_L_u.txt. -/
theorem pointwise (hk : 3 < k.re) (p : Point) :
    divergence k p = evalAt k (p.1,0) Period.d.denote * jet k 6 Period.Y.denote p := by
  have hd := Density.derivative hk p _ _ _ _ _ _ (field_delta k p) (field_e k p) (field_A k p)
  change fieldV k p (jet k 5 1) = _ + (k-5) * jet k 6 1 p * fieldV k p B at hd
  have hj : jet k 6 Period.Y.denote p = jet k 6 1 p * evalAt k p Period.Y.denote := by
    simp only [jet, map_one, mul_one]; ring
  rw [product_rule hk, hd, field_B, cancel_B hk, hj]
  linear_combination jet k 6 1 p * cert_eq k p

theorem integrated (k : ℂ) (hk : 3 < k.re) (t : ℝ) :
    evalAt k (t,0) Period.d.denote * integrate (jet k 6 Period.Y.denote) t = 0 := by
  have h : integrate (divergence k) t = 0 := by
    have h₀ := angular_integrable cube_compact (Flux.continuous hk qa 0) t
    have h₁ := angular_integrable cube_compact (Flux.continuous hk qb 1) t
    have h₂ := angular_integrable cube_compact (Flux.continuous hk qc 2) t
    unfold integrate divergence
    have h01 : Integrable (fun a => fluxDiv k qa 0 (t,a) + fluxDiv k qb 1 (t,a))
        (volume.restrict cube) := h₀.add h₁
    rw [integral_add h01 h₂, integral_add h₀ h₁]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (cancellation hk qa 0 t)
      (cancellation hk qb 1 t)) (cancellation hk qc 2 t)).trans (by ring)
  unfold integrate at *
  simp only [pointwise hk, integral_const_mul] at h
  exact h

end Cue.Stokes
