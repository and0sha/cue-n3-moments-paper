import Cue.Period
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Symbolic identities valid for any four polynomial inputs.
No evaluation of the certificate files is used in this module. -/
namespace Cue.Period
open Cue.Input Cue.Poly
open MvPolynomial (pderiv)

set_option maxHeartbeats 1200000

@[simp] theorem nat_0 : denote 0 = 0 := by simpa using denote_ofNat 0
@[simp] theorem nat_1 : denote 1 = 1 := by simpa using denote_ofNat 1
@[simp] theorem nat_2 : denote 2 = 2 := by simpa using denote_ofNat 2
@[simp] theorem nat_3 : denote 3 = 3 := by simpa using denote_ofNat 3
@[simp] theorem nat_4 : denote 4 = 4 := by simpa using denote_ofNat 4
@[simp] theorem nat_5 : denote 5 = 5 := by simpa using denote_ofNat 5
@[simp] theorem nat_6 : denote 6 = 6 := by simpa using denote_ofNat 6
@[simp] theorem nat_9 : denote 9 = 9 := by simpa using denote_ofNat 9
@[simp] theorem nat_18 : denote 18 = 18 := by simpa using denote_ofNat 18
@[simp] theorem nat_27 : denote 27 = 27 := by simpa using denote_ofNat 27

private theorem dn (i : Idx) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (OfNat.ofNat n : Ring6) = 0 := by
  have hn : MvPolynomial.pderiv i (n : Ring6) = 0 := by
    rw [← MvPolynomial.C_eq_coe_nat (R := ℤ), MvPolynomial.pderiv_C]
  simpa only [Nat.cast_ofNat] using hn

@[simp] private theorem dn_2 (i : Idx) : pderiv i (2 : Ring6) = 0 := dn i 2
@[simp] private theorem dn_3 (i : Idx) : pderiv i (3 : Ring6) = 0 := dn i 3
@[simp] private theorem dn_4 (i : Idx) : pderiv i (4 : Ring6) = 0 := dn i 4
@[simp] private theorem dn_18 (i : Idx) : pderiv i (18 : Ring6) = 0 := dn i 18
@[simp] private theorem dn_27 (i : Idx) : pderiv i (27 : Ring6) = 0 := dn i 27

theorem EA_HA : (E A).denote - (H A).denote = -2 * A.denote := by
  simp [A, E, H, e₀, e₁, e₂, e₃, MvPolynomial.pderiv_X]
  ring

/-- The factor W = X A / A involves no division, even at zeros of A. -/
theorem tangent (v : Fields) : (X v A).denote = A.denote * (W v).denote := by
  simp only [X, W, b, c, c0, denote_reduce, denote_mul, denote_add,
    denote_sub, denote_neg, nat_2]
  linear_combination (a v).denote * EA_HA

theorem tangent_axes (v : Fields) :
    (a v).denote = e₃.denote * v.f.denote ∧
    (c v).denote = e₀.denote * (c0 v).denote := by
  simp only [a, c, denote_mul, and_self]

/-- After clearing e₀e₃ the term T agrees with the rational formula. -/
theorem logarithmic (v : Fields) :
    e₀.denote * e₃.denote * (T v).denote =
      3 * e₀.denote * e₃.denote * (b v).denote +
      e₀.denote * e₂.denote * (a v).denote -
      e₁.denote * e₃.denote * (c v).denote := by
  simp only [T, a, c, denote_reduce, denote_add, denote_sub, denote_mul, nat_3]
  ring

/-- Homogeneous discriminant weights in the E,H,F basis. -/
theorem discriminant_weights :
    (E disc).denote = 0 ∧ (H disc).denote = 6 * disc.denote ∧ (F disc).denote = 0 := by
  simp [E, H, F, disc, e₀, e₁, e₂, e₃, MvPolynomial.pderiv_X]
  repeat' constructor
  all_goals ring

/-- The recurrence before substitution is exactly the formal Euler one. -/
theorem q_succ (i : ℕ) :
    (q 1 k (i+1)).denote =
      B.denote * (u.denote * pderiv 5 (q 1 k i).denote) +
      (k.denote - (i : Ring6)) * (u.denote * pderiv 5 B.denote) * (q 1 k i).denote := by
  rw [q]
  simp only [denote_reduce, denote_mul, denote_add, denote_sub, denote_diff,
    nat_1, denote_cn, MvPolynomial.C_eq_coe_nat, one_mul]
  ring

private theorem fold (l : List Poly) (s : Poly) :
    (l.foldl (· + ·) s).denote = s.denote + (l.map denote).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, ih, denote_add, List.map_cons,
      List.sum_cons, add_assoc]

theorem weighted_sum (scale param : Poly) (n : ℕ) (op : List Poly) :
    (weighted scale param n op).denote =
      ∑ i ∈ Finset.range (n+1), op[i]!.denote *
        ((scale.denote*B.denote)^(n-i) * (q scale param i).denote) := by
  unfold weighted
  rw [denote_reduce, fold, List.map_map]
  simp only [Function.comp_def, denote_mul, denote_pow, nat_0, zero_add]
  have eqr : (List.range (n+1)).toFinset = Finset.range (n+1) := by
    ext i
    simp
  rw [← List.sum_toFinset _ List.nodup_range, eqr]

end Cue.Period
