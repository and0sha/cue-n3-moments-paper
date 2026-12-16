import Cue.FieldAlgebra
import Cue.Certificates

/-! Specialization of the polynomial identities to the moving torus.
The identities hold even over the zero set of A. -/

noncomputable section
namespace Cue.FieldBridge

open ZeroLocus Poly Input

private theorem eval_e₀ (k : ℂ) (p : Point) : evalAt k p Period.e₀.denote = 1 := by
  rw [Period.e₀, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₁ (k : ℂ) (p : Point) : evalAt k p Period.e₁.denote = e₁ p := by
  rw [Period.e₁, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₂ (k : ℂ) (p : Point) : evalAt k p Period.e₂.denote = e₂ p := by
  rw [Period.e₂, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

private theorem eval_e₃ (k : ℂ) (p : Point) : evalAt k p Period.e₃.denote = e₃ p := by
  rw [Period.e₃, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

theorem trace_eq (k : ℂ) (p : Point) :
    evalAt k p (Period.a mainF).denote * e₂ p +
      evalAt k p (Period.b mainF).denote * (3 * e₃ p) +
      evalAt k p (Period.c mainF).denote * (e₁ p * e₃ p) =
    e₃ p * (evalAt k p (Period.T mainF).denote +
      2 * e₁ p * evalAt k p (Period.c mainF).denote) := by
  have h := congrArg (fun q => evalAt k p q) (Period.logarithmic mainF)
  simp only [map_mul, map_add, map_sub, map_ofNat, eval_e₀, eval_e₁, eval_e₂, eval_e₃] at h
  linear_combination -h

theorem tangent_eq (k : ℂ) (p : Point) :
    evalAt k p (Period.X mainF Period.A).denote = A p * evalAt k p (Period.W mainF).denote := by
  rw [Period.tangent, map_mul, eval_A]

theorem eval_k (k : ℂ) (p : Point) : evalAt k p Period.k.denote = k := by
  rw [Period.k, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

theorem eval_u (k : ℂ) (p : Point) : evalAt k p Period.u.denote = u p := by
  rw [Period.u, denote_var, evalAt, Period.atPoint, MvPolynomial.eval₂Hom_X']; rfl

theorem d_angles (k : ℂ) (p : Point) :
    evalAt k p Period.d.denote = evalAt k (p.1, 0) Period.d.denote := by
  simp only [Period.d, denote_mul, denote_add, denote_sub, denote_pow,
    Period.nat_1, Period.nat_2, Period.nat_3, Period.nat_4, Period.nat_5,
    map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, eval_k, eval_u]
  rfl

theorem cert_eq (k : ℂ) (p : Point) :
    B p * (evalAt k p (Period.J mainF 9).denote -
      (k + 3) * evalAt k p (Period.T mainF).denote +
        k * evalAt k p (Period.W mainF).denote) +
      (k - 5) * evalAt k p (Period.X mainF Period.B).denote =
    evalAt k (p.1, 0) Period.d.denote * evalAt k p Period.Y.denote := by
  have h := congrArg (fun q => evalAt k p q) Certificates.moment32
  simp only [Period.R, denote_reduce, denote_add, denote_sub, denote_mul,
    Period.nat_3, Period.nat_5, map_add, map_sub, map_mul, map_ofNat,
    eval_k, eval_B] at h
  rw [← d_angles]
  exact h

end Cue.FieldBridge
