import Cue.JetPoly
import Cue.JetRec
import Cue.JetGrowth

/-! # Six normalized convergent coefficient sequences at s = 1
The ordinary coefficient matrix is independent of the root. Its
length is finite, so a common geometric bound controls every row.
The number R can depend on the chosen k and the exponent z. -/
noncomputable section
namespace Cue.JetFinal
open JetBase JetRec EdgeData ResidueParameter

variable {k z : ℂ} {A : ℕ → ℕ → ℂ} {M n j m : ℕ} {B : ℝ}

theorem term_bound (hB : 0 ≤ B)
    (hr : ‖A j (m+1) * (falling (z+↑(n-(m+1))) j / ind k (-(z+n)))‖ ≤ B)
    {a : ℕ → ℂ} {U : ℝ} (hu : 0 ≤ U) (hs : ∀ i < n, ‖a i‖ ≤ U) :
    ‖term A z a n j (m+1) / ind k (-(z+n))‖ ≤ B * U := by
  rw [term]
  split
  · rename_i he
    rw [← mul_assoc,← div_mul_eq_mul_div,mul_div_assoc,norm_mul]
    exact mul_le_mul hr (hs _ (by omega)) (norm_nonneg _) hB
  · simpa only [zero_div,norm_zero] using mul_nonneg hB hu

theorem geometric_of_nonresonant (M : ℕ) (A : ℕ → ℕ → ℂ) (z : ℂ) (hk : Cone.Nonresonant k) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n, ‖seq M A k z n‖ ≤ R^n := by
  have bound (j m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, j ∈ Finset.range 7 →
      ‖A j (m+1) * (falling (z+↑(n-(m+1))) j / ind k (-(z+n)))‖ ≤ B := by
    by_cases hj : j ∈ Finset.range 7
    · obtain ⟨C,hC⟩ := JetGrowth.bound_of_nonresonant hk z hj (m+1)
      refine ⟨‖A j (m+1)‖ * |C|,by positivity,fun n _ => ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC _).trans (le_abs_self _)) (norm_nonneg _)
    exact ⟨0,le_rfl,fun _ h => False.elim (hj h)⟩
  choose C hC hc using bound
  let S := ∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range M, C j m
  let R := max 1 S
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R,hR,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [zero]
    have hp : 0 ≤ R^n := pow_nonneg (zero_le_one.trans hR) n
    have hs (i : ℕ) (hi : i < n+1) : ‖seq M A k z i‖ ≤ R^n :=
      (ih i hi).trans (pow_le_pow_right₀ hR (by omega))
    rw [step _ _ _ _ (Nat.succ_pos n),neg_div,norm_neg,lower,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (show S ≤ R from le_max_right _ _) hp)
    unfold S
    rw [Finset.sum_div,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [Finset.sum_div,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    exact term_bound (hC j m) (hc j m _ hj) hp hs

theorem geometric (M : ℕ) (A : ℕ → ℕ → ℂ) (z : ℂ) (hk : k ∈ domain) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n, ‖seq M A k z n‖ ≤ R^n :=
  geometric_of_nonresonant M A z hk.2

theorem modes_of_nonresonant (hk : Cone.Nonresonant k) :
    ∃ (N:ℕ) (A:ℕ → ℕ → ℂ), 0 < N ∧ A 6 0 ≠ 0 ∧
      (∀ j ∈ Finset.range 7, ∀ x : ℂ, OrdBase.q k j (1+x) * x^3 =
        x^j * ∑ m ∈ Finset.range N, A j m * x^m) ∧
      ∀ z : ℂ, Root k z → ∃ (a : ℕ → ℂ) (R:ℝ), 1 ≤ R ∧ a 0 = 1 ∧
        (∀ n, ‖a n‖ ≤ R^n) ∧ (∀ n : ℕ, ∑ j ∈ Finset.range 7,
          ∑ m ∈ Finset.range N, (if m ≤ n then A j m * (falling (z+↑(n-m)) j * a (n-m))
            else 0) = 0) := by
  obtain ⟨N,A,hN,hu,hq,h₀,ha⟩ := JetPoly.normal_of_nonresonant hk
  rcases N with _ | M
  · exact False.elim (Nat.not_lt_zero _ hN)
  refine ⟨M+1,A,hN,hu,hq,fun z hz => ?_⟩
  obtain ⟨R,hR,hr⟩ := geometric_of_nonresonant M A z hk
  exact ⟨seq M A k z,R,hR,zero M A k z,hr,recurrence_of_nonresonant M hk hz h₀ ha⟩

theorem modes (hk : k ∈ domain) :
    ∃ (N:ℕ) (A:ℕ → ℕ → ℂ), 0 < N ∧ A 6 0 ≠ 0 ∧
      (∀ j ∈ Finset.range 7, ∀ x : ℂ, OrdBase.q k j (1+x) * x^3 =
        x^j * ∑ m ∈ Finset.range N, A j m * x^m) ∧
      ∀ z : ℂ, Root k z → ∃ (a : ℕ → ℂ) (R:ℝ), 1 ≤ R ∧ a 0 = 1 ∧
        (∀ n, ‖a n‖ ≤ R^n) ∧ (∀ n : ℕ, ∑ j ∈ Finset.range 7,
          ∑ m ∈ Finset.range N, (if m ≤ n then A j m * (falling (z+↑(n-m)) j * a (n-m))
            else 0) = 0) :=
  modes_of_nonresonant hk.2

end Cue.JetFinal
