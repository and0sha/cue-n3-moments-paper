import Cue.PackedModel

/-!
# Operator bounds, gauge transform and leading factor

The checks reduce in the Lean kernel. The homogeneous degree here is
zero, so the two variables k and u (or s) suffice.
-/
namespace Cue.Certificates
open Cue.Input Cue.Period Cue.Poly Cue.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem degreeBounds :
    P.length = 7 ∧ Q.length = 7 ∧
    (P ++ Q).all (fun p => p.terms.all fun t => t.1.u ≤ 11 && t.1.k ≤ 10 &&
      t.1.a == 0 && t.1.b == 0 && t.1.c == 0 && t.1.d == 0) = true := by
  decide +kernel

/-- Domain condition for reversing the polynomial in u. -/
theorem degree_u (p : Poly) (hp : p ∈ P) : ∀ t ∈ p.terms, t.1.u ≤ 11 := by
  intro t ht
  have h := List.all_eq_true.mp degreeBounds.2.2 p (List.mem_append_left _ hp)
  have hx := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx.1.1.1.1.1

def operatorRadix : Radix := ⟨48,1,11,12⟩

theorem gauge_all : ∀ j : Fin 7, Witness.verify operatorRadix
    Model.Q[j.val]! (Model.gaugeCoeff j.val) = true := by
  decide +kernel

/-- The seven coefficient identities defining the s-operator of (3.2). -/
theorem gauge (j : Fin 7) : Q[j.val]!.denote = (gaugeCoeff j.val).denote := by
  have h := Witness.sound _ _ _ (gauge_all j)
  fin_cases j <;> exact h

/-- Factorization (3.3) with the polynomial (3.4). -/
theorem leading_factor : Q[6]!.denote = leading.denote :=
  Witness.certify operatorRadix Model.Q[6]! Model.leading rfl rfl (by decide +kernel)

end Cue.Certificates
