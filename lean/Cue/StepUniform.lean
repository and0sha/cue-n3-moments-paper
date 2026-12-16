import Cue.SeriesLadder

/-! The ordinary Frobenius recurrence can be chosen uniformly in the parameter.
Extract coefficient m+j of x³ qⱼ instead of dividing by a varying polynomial. -/
noncomputable section
namespace Cue.StepUniform
open Polynomial EdgeData OrdStir OrdBase JetBase

theorem poly (p : Poly) :
    ∃ P : ℂ[X][X], ∀ k x : ℂ, eval x (P.map (evalRingHom k)) = ev k (1+x) p := by
  unfold ev
  induction p.denote using MvPolynomial.induction_on with
  | C n => exact ⟨C (C (n:ℂ)),fun k x => by simp [Period.atPoint]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun k x => by rw [Polynomial.map_add,eval_add,hP,hQ,_root_.map_add]⟩
  | mul_X p m hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P * (if m = 5 then 1+X else C (if m = 4 then X else 0)), fun k x => ?_⟩
    rw [Polynomial.map_mul,eval_mul,hP,_root_.map_mul]
    by_cases h : m = 5
    · simp [h,Period.atPoint,Gauge.coordinates]
    · by_cases e : m = 4 <;> simp [e,h,Period.atPoint,Gauge.coordinates]

theorem raw (j : ℕ) :
    ∃ P : ℂ[X][X], ∀ k x : ℂ, eval x (P.map (evalRingHom k)) = q k j (1+x)*x^3 := by
  choose P hP using fun i : ℕ => poly Input.Q[i]!
  refine ⟨(∑ i ∈ Finset.range 7, P i * (C (C (stir i j)) * (1+X)^j))*X^3, fun k x => ?_⟩
  simp only [Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,show ∀ z : ℂ, (evalRingHom k) (C z) = z from fun z => eval_C,eval_C,
    eval_finset_sum,eval_mul,hP,eval_pow,eval_add,eval_one,eval_X]
  rfl

structure Uniform (M : ℕ) (A : ℂ → ℕ → ℕ → ℂ) : Prop where
  norm : ∀ k j, j ∈ Finset.range 7 → ∀ x : ℂ, q k j (1+x)*x^3 =
    x^j * ∑ m ∈ Finset.range (M+1), A k j m * x^m
  start : ∀ k j, j ∈ Finset.range 7 → A k j 0 = lead k j
  zero : ∀ k j m, m+j < 3 → A k j m = 0
  cont : ∀ j m, Continuous (fun k => A k j m)

theorem exists_uniform : ∃ M A, Uniform M A := by
  choose P hP using raw
  let M := (Finset.range 7).sup (fun j => (P j).natDegree)
  let A (k : ℂ) (j m : ℕ) := eval k ((P j).coeff (m+j))
  have he (k : ℂ) (j : ℕ) (hj : j ∈ Finset.range 7) :
      ∃ F : ℂ[X], (∀ x, q k j (1+x)*x^3 = x^j * eval x F) ∧
        F.coeff 0 = lead k j ∧ (∀ m, m+j < 3 → F.coeff m = 0) ∧
        F.natDegree ≤ M ∧ (∀ m, A k j m = F.coeff m) := by
    obtain ⟨F,hF,h₀,hz⟩ := JetPoly.regular k j hj
    have hp : (P j).map (evalRingHom k) = F * X^j := by
      apply Polynomial.funext
      intro x
      rw [hP,hF,eval_mul,eval_pow,eval_X,mul_comm]
    refine ⟨F,hF,h₀,hz,?_,fun m => ?_⟩
    · have hh : ((P j).map (evalRingHom k)).natDegree ≤ M :=
        natDegree_map_le.trans (Finset.le_sup (f := fun j => (P j).natDegree) hj)
      by_cases h : F = 0
      · simp [h]
      rw [hp,natDegree_mul_X_pow j h] at hh
      omega
    · rw [← coeff_mul_X_pow F j m,← hp,coeff_map]
      rfl
  refine ⟨M,A,fun k j hj x => ?_,fun k j hj => ?_,fun k j m hm => ?_,fun j m => ?_⟩
  · obtain ⟨F,hF,_,_,hd,ha⟩ := he k j hj
    rw [hF,eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp_rw [ha]
  · obtain ⟨F,_,h₀,_,_,ha⟩ := he k j hj
    exact (ha 0).trans h₀
  · obtain ⟨F,_,_,hz,_,ha⟩ := he k j (Finset.mem_range.mpr (by omega))
    exact (ha m).trans (hz m hm)
  · unfold A
    simp_rw [eval_eq_sum_range]
    fun_prop

end Cue.StepUniform
