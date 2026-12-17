import Cue.ZeroLocus
import Cue.PackedModel

/-!
# Dehomogenized fields on the Weyl torus

The three root vector fields have velocities 1, xᵢ, xᵢ². For the third
field the fourth homogeneous coordinate introduces an Euler correction.
We prove that correction for every polynomial, certify the needed
degrees and recover the two algebraic combinations of Section 3.1.
-/

namespace Cue.FieldAlgebra

open ZeroLocus Poly Input
open MvPolynomial (pderiv)

/-- Euler operator only in the four homogeneous coordinates. -/
def degree (q : Poly) : Poly :=
  Period.e₀ * diff 0 q + Period.e₁ * diff 1 q +
    Period.e₂ * diff 2 q + Period.e₃ * diff 3 q

noncomputable section

/-- Induced velocities in the order e₀, e₁, e₂, e₃, k, u.
Only d = 0, 1, 2 are used. -/
def shift (d : ℕ) (p : Point) (m : Idx) : ℂ :=
  match d, m.val with
  | 0, 1 => 3
  | 0, 2 => 2 * e₁ p
  | 0, 3 => e₂ p
  | 1, 1 => e₁ p
  | 1, 2 => 2 * e₂ p
  | 1, 3 => 3 * e₃ p
  | 2, 1 => e₁ p ^ 2 - 2 * e₂ p
  | 2, 2 => e₁ p * e₂ p - 3 * e₃ p
  | 2, 3 => e₁ p * e₃ p
  | _, _ => 0

def action (d : ℕ) (k : ℂ) (p : Point) (q : Ring6) : ℂ :=
  ∑ i : Idx, shift d p i * evalAt k p (pderiv i q)

private theorem action_expand (d : ℕ) (k : ℂ) (p : Point) (q : Ring6) :
    action d k p q =
      shift d p 1 * evalAt k p (pderiv 1 q) +
      shift d p 2 * evalAt k p (pderiv 2 q) +
      shift d p 3 * evalAt k p (pderiv 3 q) := by
  have h0 : shift d p 0 = 0 := by unfold shift; split <;> simp_all
  have h4 : shift d p 4 = 0 := by unfold shift; split <;> simp_all
  have h5 : shift d p 5 = 0 := by unfold shift; split <;> simp_all
  simp [action, Fin.sum_univ_succ, h0, h4, h5, add_assoc]

private theorem eval_e₀ (k : ℂ) (p : Point) : evalAt k p Period.e₀.denote = 1 := by
  rw [Period.e₀, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₁ (k : ℂ) (p : Point) : evalAt k p Period.e₁.denote = e₁ p := by
  rw [Period.e₁, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₂ (k : ℂ) (p : Point) : evalAt k p Period.e₂.denote = e₂ p := by
  rw [Period.e₂, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₃ (k : ℂ) (p : Point) : evalAt k p Period.e₃.denote = e₃ p := by
  rw [Period.e₃, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

theorem action_E (k : ℂ) (p : Point) (q : Poly) :
    action 0 k p q.denote = evalAt k p (Period.E q).denote := by
  simp only [action_expand, Period.E, denote_mul, denote_add, denote_diff,
    Period.nat_2, Period.nat_3, map_add, map_mul, map_ofNat, eval_e₀, eval_e₁, eval_e₂, mul_one]
  rfl

theorem action_H (k : ℂ) (p : Point) (q : Poly) :
    action 1 k p q.denote = evalAt k p (Period.H q).denote := by
  simp only [action_expand, Period.H, denote_mul, denote_add, denote_diff,
    Period.nat_2, Period.nat_3, map_add, map_mul, map_ofNat, eval_e₁, eval_e₂, eval_e₃]
  rfl

theorem action_F (k : ℂ) (p : Point) (q : Poly) :
    action 2 k p q.denote = evalAt k p (Period.F q).denote +
      e₁ p * evalAt k p (degree q).denote := by
  simp only [action_expand, Period.F, degree, denote_mul, denote_add, denote_neg,
    denote_sub, denote_diff, Period.nat_2, Period.nat_3, map_add, map_mul, map_ofNat,
    map_sub, map_neg, eval_e₀, eval_e₁, eval_e₂, eval_e₃, one_mul]
  change (e₁ p ^ 2 - 2 * e₂ p) * _ + (e₁ p * e₂ p - 3 * e₃ p) * _ +
    e₁ p * e₃ p * _ = _
  ring

open Packed in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Homogeneity of the third coefficient, tested directly on the
polynomial built from the original certificate data. -/
theorem degree_c :
    (degree (Period.c mainF)).denote = 5 * (Period.c mainF).denote := by
  have he : (degree (Period.c mainF)).denote = (5 * Period.c mainF).denote :=
    Witness.certify ⟨64,6,15,20⟩ (Model.degree (Model.c Model.main))
      (5 * Model.c Model.main) rfl rfl (by decide +kernel)
  simpa only [denote_mul, Period.nat_5] using he

theorem degree_A : (degree Period.A).denote = Period.A.denote := by
  simp [degree, Period.A, Period.e₀, Period.e₁, Period.e₂, Period.e₃,
    MvPolynomial.pderiv_X]
  ring

theorem degree_B : (degree Period.B).denote = Period.B.denote := by
  simp [degree, Period.B, Period.e₀, Period.e₁, Period.e₂, Period.e₃, Period.u,
    MvPolynomial.pderiv_X]
  ring

theorem action_F_c (k : ℂ) (p : Point) :
    action 2 k p (Period.c mainF).denote =
      evalAt k p (Period.F (Period.c mainF)).denote +
        5 * e₁ p * evalAt k p (Period.c mainF).denote := by
  rw [action_F, degree_c, map_mul, map_ofNat]
  ring

/-- Derivatives of the three dehomogenized field coefficients. -/
theorem action_sum (k : ℂ) (p : Point) :
    action 0 k p (Period.a mainF).denote +
      action 1 k p (Period.b mainF).denote +
      action 2 k p (Period.c mainF).denote =
        evalAt k p (Period.J mainF 9).denote -
        9 * evalAt k p (Period.b mainF).denote +
        5 * e₁ p * evalAt k p (Period.c mainF).denote := by
  rw [action_E, action_H, action_F_c]
  simp only [Period.J, denote_reduce, denote_add, denote_mul, Period.nat_9,
    map_add, map_mul, map_ofNat]
  ring

/-- The root field applied to a form of homogeneous degree one.
The extra term records the correction from e₀ = 1. -/
theorem action_X (k : ℂ) (p : Point) (q : Poly) (hq : (degree q).denote = q.denote) :
    evalAt k p (Period.a mainF).denote * action 0 k p q.denote +
      evalAt k p (Period.b mainF).denote * action 1 k p q.denote +
      evalAt k p (Period.c mainF).denote * action 2 k p q.denote =
        evalAt k p (Period.X mainF q).denote +
        evalAt k p (Period.c mainF).denote * e₁ p * evalAt k p q.denote := by
  rw [action_E, action_H, action_F, hq]
  simp only [Period.X, denote_add, denote_mul, map_add, map_mul]
  ring

theorem action_X_A (k : ℂ) (p : Point) :
    evalAt k p (Period.a mainF).denote * action 0 k p Period.A.denote +
      evalAt k p (Period.b mainF).denote * action 1 k p Period.A.denote +
      evalAt k p (Period.c mainF).denote * action 2 k p Period.A.denote =
        evalAt k p (Period.X mainF Period.A).denote +
        evalAt k p (Period.c mainF).denote * e₁ p * evalAt k p Period.A.denote :=
  action_X k p _ degree_A

theorem action_X_B (k : ℂ) (p : Point) :
    evalAt k p (Period.a mainF).denote * action 0 k p Period.B.denote +
      evalAt k p (Period.b mainF).denote * action 1 k p Period.B.denote +
      evalAt k p (Period.c mainF).denote * action 2 k p Period.B.denote =
        evalAt k p (Period.X mainF Period.B).denote +
        evalAt k p (Period.c mainF).denote * e₁ p * evalAt k p Period.B.denote :=
  action_X k p _ degree_B

end
end Cue.FieldAlgebra
