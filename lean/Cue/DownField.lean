import Cue.Stokes
import Cue.Equation

/-!
# The angular field for the descending shift

The field in certificate_down.json is evaluated at k. Its base
density is taken at k−1 and multiplied by B²/e₃. This represents
the flux at k with denominator A B⁴ without ever dividing by A.
-/
noncomputable section
namespace Cue.DownField

open ZeroLocus Poly Input Angular FieldAlgebra FieldBridge Density Flux Torus MeasureTheory
set_option maxHeartbeats 2400000

open Packed in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_c :
    (degree (Period.c downF)).denote = 5 * (Period.c downF).denote := by
  have he : (degree (Period.c downF)).denote = (5 * Period.c downF).denote :=
    Witness.certify ⟨48,6,12,15⟩ (Model.degree (Model.c Model.down))
      (5 * Model.c Model.down) rfl rfl (by decide +kernel)
  simpa only [denote_mul, Period.nat_5] using he

theorem action_F_c (k : ℂ) (p : Point) :
    action 2 k p (Period.c downF).denote =
      evalAt k p (Period.F (Period.c downF)).denote +
        5 * e₁ p * evalAt k p (Period.c downF).denote := by
  rw [action_F, degree_c, map_mul, map_ofNat]
  ring

/-- Derivatives of the three dehomogenized field coefficients. -/
theorem action_sum (k : ℂ) (p : Point) :
    action 0 k p (Period.a downF).denote +
      action 1 k p (Period.b downF).denote +
      action 2 k p (Period.c downF).denote =
        evalAt k p (Period.J downF 9).denote -
        9 * evalAt k p (Period.b downF).denote +
        5 * e₁ p * evalAt k p (Period.c downF).denote := by
  rw [action_E, action_H, action_F_c]
  simp only [Period.J, denote_reduce, denote_add, denote_mul, Period.nat_9,
    map_add, map_mul, map_ofNat]
  ring

/-- The root field applied to a form of homogeneous degree one.
The extra term records the correction from e₀ = 1. -/
theorem action_X (k : ℂ) (p : Point) (q : Poly) (hq : (degree q).denote = q.denote) :
    evalAt k p (Period.a downF).denote * action 0 k p q.denote +
      evalAt k p (Period.b downF).denote * action 1 k p q.denote +
      evalAt k p (Period.c downF).denote * action 2 k p q.denote =
        evalAt k p (Period.X downF q).denote +
        evalAt k p (Period.c downF).denote * e₁ p * evalAt k p q.denote := by
  rw [action_E, action_H, action_F, hq]
  simp only [Period.X, denote_add, denote_mul, map_add, map_mul]
  ring

theorem action_X_A (k : ℂ) (p : Point) :
    evalAt k p (Period.a downF).denote * action 0 k p Period.A.denote +
      evalAt k p (Period.b downF).denote * action 1 k p Period.A.denote +
      evalAt k p (Period.c downF).denote * action 2 k p Period.A.denote =
        evalAt k p (Period.X downF Period.A).denote +
        evalAt k p (Period.c downF).denote * e₁ p * evalAt k p Period.A.denote :=
  action_X k p _ degree_A

theorem action_X_B (k : ℂ) (p : Point) :
    evalAt k p (Period.a downF).denote * action 0 k p Period.B.denote +
      evalAt k p (Period.b downF).denote * action 1 k p Period.B.denote +
      evalAt k p (Period.c downF).denote * action 2 k p Period.B.denote =
        evalAt k p (Period.X downF Period.B).denote +
        evalAt k p (Period.c downF).denote * e₁ p * evalAt k p Period.B.denote :=
  action_X k p _ degree_B
theorem eval_e₀ (k : ℂ) (p : Point) : evalAt k p Period.e₀.denote = 1 := by
  rw [Period.e₀, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₁ (k : ℂ) (p : Point) : evalAt k p Period.e₁.denote = e₁ p := by
  rw [Period.e₁, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₂ (k : ℂ) (p : Point) : evalAt k p Period.e₂.denote = e₂ p := by
  rw [Period.e₂, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₃ (k : ℂ) (p : Point) : evalAt k p Period.e₃.denote = e₃ p := by
  rw [Period.e₃, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

theorem trace_eq (k : ℂ) (p : Point) :
    evalAt k p (Period.a downF).denote * e₂ p +
      evalAt k p (Period.b downF).denote * (3 * e₃ p) +
      evalAt k p (Period.c downF).denote * (e₁ p * e₃ p) =
    e₃ p * (evalAt k p (Period.T downF).denote +
      2 * e₁ p * evalAt k p (Period.c downF).denote) := by
  have h := congrArg (fun q => evalAt k p q) (Period.logarithmic downF)
  simp only [map_mul, map_add, map_sub, map_ofNat, eval_e₀, eval_e₁, eval_e₂, eval_e₃] at h
  linear_combination -h

theorem tangent_eq (k : ℂ) (p : Point) :
    evalAt k p (Period.X downF Period.A).denote = A p * evalAt k p (Period.W downF).denote := by
  rw [Period.tangent, map_mul, eval_A]

local notation "qa" => (Poly.denote (Period.a downF))
local notation "qb" => (Poly.denote (Period.b downF))
local notation "qc" => (Poly.denote (Period.c downF))
local notation "qT" => (Poly.denote (Period.T downF))
local notation "qW" => (Poly.denote (Period.W downF))
local notation "qJ" => (Poly.denote (Period.J downF 9))
local notation "qX" => (Poly.denote (Period.X downF Period.B))

def fieldV (k : ℂ) (p : Point) :=
  dir p (evalAt k p qa) (evalAt k p qb) (evalAt k p qc)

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


def dm (k : ℂ) := (k+2)*(2*k-1)*(k-1)*(k-2)*(k-3)

def U := (Period.weighted 1 Period.k 5 dn.tail).denote

theorem cert (k : ℂ) (p : Point) :
    B p * (evalAt k p qJ - (k + 3) * evalAt k p qT +
      (k-1) * evalAt k p qW) + (k - 4) * evalAt k p qX =
    dm k * (A p * evalAt k p U - 9 * evalAt k p dn[0]!.denote * e₃ p * B p^4) := by
  have h := congrArg (fun q => evalAt k p q) Certificates.shift_down
  simp only [Period.shiftLHS, Period.shiftDownRHS, Period.dm, Bool.false_eq_true, if_false,
    denote_reduce, denote_add, denote_sub, denote_mul, denote_pow,
    Period.nat_1, Period.nat_2, Period.nat_3, Period.nat_4, Period.nat_9,
    map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eval_A, eval_B, eval_e₀, eval_e₃,
    eval_k, mul_one] at h
  simp only [dm, U, Nat.cast_ofNat, Nat.cast_one]
  exact h

end Cue.DownField
