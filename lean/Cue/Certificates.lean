import Cue.Period

/-!
The large closed calculations are deliberately isolated in this file.
They use native_decide, so their trust boundary includes the Lean compiler.
Theorems conclude equality in MvPolynomial (Fin 6) ℤ via Poly.sound.
The analytic proofs and the soundness of the calculator do not import this file.
-/
namespace Cue.Certificates
open Cue.Input Cue.Period Cue.Poly

/-- All eight data files parsed successfully. -/
theorem inputs : parsed = true := by native_decide

theorem degreeBounds :
    P.length = 7 ∧ Q.length = 7 ∧
    (P ++ Q).all (fun p => p.terms.all fun t => t.1.u ≤ 11 && t.1.k ≤ 10 &&
      t.1.a == 0 && t.1.b == 0 && t.1.c == 0 && t.1.d == 0) = true := by
  native_decide

/-- Domain condition for reversing the polynomial in u. -/
theorem degree_u (p : Poly) (hp : p ∈ P) : ∀ t ∈ p.terms, t.1.u ≤ 11 := by
  intro t ht
  have h := List.all_eq_true.mp degreeBounds.2.2 p (List.mem_append_left _ hp)
  have hx := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx.1.1.1.1.1

theorem gauge_all : ∀ j : Fin 7, check Q[j.val]! (gaugeCoeff j.val) = true := by
  native_decide

/-- The seven coefficient identities defining the s-operator of (3.2). -/
theorem gauge (j : Fin 7) : Q[j.val]!.denote = (gaugeCoeff j.val).denote :=
  sound _ _ (gauge_all j)

/-- Factorization (3.3) with the polynomial (3.4). -/
theorem leading_factor : Q[6]!.denote = leading.denote :=
  sound _ _ (by native_decide)

/-- The exact polynomial part of Theorem 3.1, with symbolic k,u.
The two sides both reduce to 5389 terms. -/
theorem moment_check : certify 5389 (lhs mainF) rhs = true := by native_decide

theorem moment32 :
    (B * R mainF + (k-5) * X mainF B).denote = (d * Y).denote :=
  certify_sound moment_check

/-- Section 4.4, denominator-cleared physical period shift k ↦ k-1. -/
theorem shift_down : (shiftLHS downF false).denote = shiftDownRHS.denote :=
  certify_sound (n := 5372) (by native_decide)

/-- Section 4.4, denominator-cleared physical period shift k ↦ k+1. -/
theorem shift_up : (shiftLHS upF true).denote = shiftUpRHS.denote :=
  certify_sound (n := 11409) (by native_decide)

/-- Section 5.3, polynomial identity underlying the flat period (5.6). -/
theorem flat56 : (flatLHS flatF).denote = flatRHS.denote :=
  certify_sound (n := 281) (by native_decide)

end Cue.Certificates
