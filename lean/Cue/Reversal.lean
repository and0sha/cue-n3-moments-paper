import Cue.Period
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Specialization of the reversed coefficient polynomials

The input is the degree bound from the polynomial certificate. No
computation of the operator data or numerical evaluation is used here.
The last position represents s on the output side, and u = 1/s on input.
-/

noncomputable section
namespace Cue.Period

open MvPolynomial Cue.Input Cue.Poly

abbrev atPoint (x : Idx → ℂ) : Ring6 →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x

private theorem eval_term (x : Idx → ℂ) (m : Exps) (n : ℤ) :
    atPoint x (denT (m,n)) =
      (n : ℂ) * ((∏ i ∈ Finset.univ.erase (5 : Idx), x i ^ m.get i) * x 5 ^ m.u) := by
  rw [denT, atPoint, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Exps.idx_apply, Int.coe_castRingHom]
  rw [← Finset.prod_erase_mul Finset.univ (fun i => x i ^ m.get i) (Finset.mem_univ (5 : Idx))]
  rfl

private theorem eval_reverse_term (m : Exps) (n : ℤ) (hm : m.u ≤ 11)
    (x : Idx → ℂ) (hx : x 5 ≠ 0) :
    atPoint x (denT ({m with u := 11 - m.u}, n)) =
      (x 5)^11 * atPoint (Function.update x 5 (x 5)⁻¹) (denT (m,n)) := by
  let y := Function.update x 5 (x 5)⁻¹
  have hp : (∏ i ∈ Finset.univ.erase (5 : Idx), x i ^ ({m with u := 11 - m.u} : Exps).get i) =
      ∏ i ∈ Finset.univ.erase (5 : Idx), y i ^ m.get i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    rw [show y i = x i by exact Function.update_of_ne hne _ _]
    fin_cases i <;> first | rfl | contradiction
  rw [eval_term, eval_term, hp, Function.update_self]
  change (n : ℂ) * (_ * (x 5)^(11-m.u)) = _
  rw [pow_sub₀ _ hx hm, inv_pow]
  ac_rfl

/-- Denotation of the exact degree-11 reversal, valid on any input
whose individual terms satisfy the degree bound. -/
theorem eval_reverse11 (p : Poly) (hp : ∀ t ∈ p.terms, t.1.u ≤ 11)
    (x : Idx → ℂ) (hx : x 5 ≠ 0) :
    atPoint x (reverse11 p).denote =
      (x 5)^11 * atPoint (Function.update x 5 (x 5)⁻¹) p.denote := by
  rcases p with ⟨l⟩
  unfold reverse11 denote
  induction l with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨m,n⟩
    have h := hp (m,n) (List.mem_cons_self ..)
    have ht := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, denL_cons, map_add, mul_add]
    rw [eval_reverse_term _ _ h x hx, ht]

private theorem eval_fold (x : Idx → ℂ) (f : ℕ → Poly) (l : List ℕ) (p : Poly) :
    atPoint x (l.foldl (fun v i => v + f i) p).denote =
      atPoint x p.denote + (l.map (fun i => atPoint x (f i).denote)).sum := by
  induction l generalizing p with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, denote_add, map_add, List.map_cons, List.sum_cons, add_assoc]

private theorem drop_range :
    ∀ j : Fin 7, ((List.range 7).drop j.val).Nodup ∧
      ((List.range 7).drop j.val).toFinset = Finset.Ico j.val 7 := by
  decide

/-- Evaluation of the coefficient of θ^j in the transformed operator.
This form of the sum matches the coefficient premise of Cue.Euler.eq32_iff. -/
theorem eval_gaugeCoeff (j : Fin 7) (x : Idx → ℂ) (hx : x 5 ≠ 0)
    (hP : P.length = 7) (hd : ∀ p ∈ P, ∀ t ∈ p.terms, t.1.u ≤ 11) :
    atPoint x (gaugeCoeff j.val).denote =
      ∑ i ∈ Finset.Ico j.val 7,
        ((x 5)^11 * atPoint (Function.update x 5 (x 5)⁻¹) P[i]!.denote) *
          (i.choose j.val : ℂ) * (-1)^j.val * (2 * x 4)^(i-j.val) := by
  unfold gaugeCoeff
  rw [eval_fold, ← List.sum_toFinset _ (drop_range j).1, (drop_range j).2]
  have hz : (0 : Poly).denote = 0 := by simpa using denote_ofNat 0
  have ho : (1 : Poly).denote = 1 := by simpa using denote_ofNat 1
  have ht : (2 : Poly).denote = 2 := by simpa using denote_ofNat 2
  rw [hz, map_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < P.length := hP.symm ▸ (Finset.mem_Ico.mp hi).2
  have hmem : P[i]! ∈ P := by
    rw [getElem!_pos P i hlt]
    exact List.getElem_mem hlt
  simp only [denote_mul, map_mul, eval_reverse11 _ (hd _ hmem) x hx, denote_cn,
      denote_pow, map_pow, denote_neg, map_neg, ho, ht, atPoint, k, denote_var, eval₂Hom_X',
      map_natCast, map_one, map_ofNat]

end Cue.Period
