import Cue.OrdBase

/-! # Diagonal of the triangular change of basis -/
noncomputable section
namespace Cue.OrdStir
open OrdBase

theorem stir_zero {i j : ℕ} (h : i < j) : stir i j = 0 := by
  induction i generalizing j with
  | zero => cases j <;> first | omega | rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ m => simp [stir,ih (show n < m by omega),ih (show n < m+1 by omega)]

theorem stir_diag (n : ℕ) : stir n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stir,ih,stir_zero (Nat.lt_succ_self _)]

theorem top (k s : ℂ) : q k 6 s = Gauge.q k 6 s * s^6 := by
  rw [q,Finset.sum_eq_single_of_mem 6 (by decide),stir_diag,one_mul]
  intro i hi h
  simp only [Finset.mem_range] at hi
  simp [stir_zero (show i < 6 by omega)]

end Cue.OrdStir
