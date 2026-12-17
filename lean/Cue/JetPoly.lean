import Cue.JetBase
import Cue.OrdStir

/-! # Polynomial normal form in the variable x = s − 1

For j below three the ordinary coefficients have a factor x^(3−j)
after normalization. This kills the potentially resonant forcing
at exponents one and two. -/
noncomputable section
namespace Cue.JetPoly
open Polynomial EdgeData OrdStir OrdBase ResidueParameter
variable {k : ℂ} {i j : ℕ}

theorem poly (k : ℂ) (p : Poly) :
    ∃ P : ℂ[X], ∀ x : ℂ, eval x P = ev k (1+x) p := by
  unfold ev
  induction p.denote using MvPolynomial.induction_on with
  | C n => exact ⟨C (n:ℂ),fun x => by simp [Period.atPoint]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun x => by rw [eval_add,hP,hQ,map_add]⟩
  | mul_X p m hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P * (if m = 5 then 1+X else C (if m = 4 then k else 0)), fun x => ?_⟩
    rw [eval_mul,hP,map_mul]
    by_cases h : m = 5
    · simp [h,Period.atPoint,Gauge.coordinates]
    · simp [h,Period.atPoint,Gauge.coordinates]

theorem raw (k : ℂ) (j : ℕ) :
    ∃ P : ℂ[X], ∀ x : ℂ, eval x P = q k j (1+x) := by
  choose P hP using fun i : ℕ => poly k Input.Q[i]!
  refine ⟨∑ i ∈ Finset.range 7, P i * (C (stir i j) * (1+X)^j), fun x => ?_⟩
  simp only [eval_finset_sum,eval_mul,hP,eval_C,eval_pow,eval_add,eval_one,eval_X]
  rfl

theorem adjusted (k : ℂ) (j : ℕ) (hj : j ∈ Finset.range 7) :
    ∃ P : ℂ[X], (∀ x : ℂ, q k j (1+x) * x^3 = x^j * eval x P) ∧
      P.coeff 0 = lead k j := by
  choose T hT using fun i => poly k (tail i)
  let P := ∑ i ∈ Finset.range 7,
    C (stir i j) * (1+X)^j * X^(i-j) * (C (lead k i)+X*T i)
  refine ⟨P,fun x => ?_,?_⟩
  · rw [q,Finset.sum_mul]
    unfold P
    rw [eval_finset_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [eval_mul,eval_pow,eval_C,eval_add,eval_one,eval_X,hT]
    rcases lt_or_ge i j with h|h
    · simp [stir_zero h]
    have he := EdgeData.coeff k (1+x) i hi
    rw [add_sub_cancel_left] at he
    rw [mul_right_comm _ _ (x^3),he,show x^i = x^j*x^(i-j) by rw [← pow_add,Nat.add_sub_of_le h]]
    ring
  · rw [coeff_zero_eq_eval_zero]
    unfold P
    rw [eval_finset_sum,Finset.sum_eq_single_of_mem j hj]
    · simp [stir_diag]
    intro i hi h
    rcases lt_or_gt_of_ne h with h|h
    · simp [stir_zero h]
    · simp [zero_pow (Nat.sub_pos_of_lt h).ne']

theorem regular (k : ℂ) (j : ℕ) (hj : j ∈ Finset.range 7) :
    ∃ P : ℂ[X], (∀ x : ℂ, q k j (1+x) * x^3 = x^j * eval x P) ∧
      P.coeff 0 = lead k j ∧ (∀ m, m+j < 3 → P.coeff m = 0) := by
  by_cases h : j < 3
  · obtain ⟨P,hP⟩ := raw k j
    refine ⟨P * X^(3-j),fun x => ?_,?_,fun m hm => ?_⟩
    · rw [eval_mul,hP,eval_pow,eval_X,← mul_assoc,mul_comm (x^j),mul_assoc,
        ← pow_add,Nat.add_sub_of_le h.le]
    · rw [coeff_mul_X_pow',if_neg (by omega)]
      interval_cases j <;> rfl
    · rw [coeff_mul_X_pow',if_neg (by omega)]
  · obtain ⟨P,hP,h₀⟩ := adjusted k j hj
    exact ⟨P,hP,h₀,fun m hm => by omega⟩

theorem normal_of_nonresonant (hk : Cone.Nonresonant k) :
    ∃ (N:ℕ) (A:ℕ → ℕ → ℂ), 0 < N ∧ A 6 0 ≠ 0 ∧
      (∀ j ∈ Finset.range 7, ∀ x : ℂ, q k j (1+x) * x^3 = x^j * ∑ m ∈ Finset.range N, A j m * x^m) ∧
      (∀ j ∈ Finset.range 7, A j 0 = lead k j) ∧ (∀ j m, m+j < 3 → A j m = 0) := by
  have h (j : ℕ) : ∃ P : ℂ[X], j ∈ Finset.range 7 →
      (∀ x : ℂ, q k j (1+x) * x^3 = x^j * eval x P) ∧
      P.coeff 0 = lead k j ∧ (∀ m, m+j < 3 → P.coeff m = 0) := by
    by_cases hj : j ∈ Finset.range 7
    · obtain ⟨P,hP⟩ := regular k j hj
      exact ⟨P,fun _ => hP⟩
    exact ⟨0,fun hj' => False.elim (hj hj')⟩
  choose P hP using h
  let N := (Finset.range 7).sup (fun j => (P j).natDegree) + 1
  refine ⟨N,fun j m => (P j).coeff m,Nat.succ_pos _,?_,?_,fun j hj => (hP j hj).2.1,?_⟩
  · change (P 6).coeff 0 ≠ 0
    rw [(hP 6 (by decide)).2.1]
    exact mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (EdgeFactors.c_ne_of_nonresonant hk)
  · intro j hj x
    rw [(hP j hj).1,eval_eq_sum_range' (show (P j).natDegree < N from
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree) hj))]
  · intro j m hm
    exact (hP j (Finset.mem_range.mpr (by omega))).2.2 m hm

theorem normal (hk : k ∈ domain) :
    ∃ (N:ℕ) (A:ℕ → ℕ → ℂ), 0 < N ∧ A 6 0 ≠ 0 ∧
      (∀ j ∈ Finset.range 7, ∀ x : ℂ, q k j (1+x) * x^3 = x^j * ∑ m ∈ Finset.range N, A j m * x^m) ∧
      (∀ j ∈ Finset.range 7, A j 0 = lead k j) ∧ (∀ j m, m+j < 3 → A j m = 0) :=
  normal_of_nonresonant hk.2

end Cue.JetPoly
