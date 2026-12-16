import Cue.EdgeResidue

/-! # Uniform separation from all finite indicial denominators
With the distinguished root removed, the factors at other roots have
imaginary parts of absolute value at least one. Translates of the
distinguished root itself contribute positive integers. -/
noncomputable section
namespace Cue.VerticalDen
open Cone EdgeData EdgeFactors

variable {k : ℂ}

theorem leading (hk : 1 ≤ |k.im|) : 1 ≤ ‖c k‖ := by
  simp only [c,norm_mul]
  repeat' apply one_le_mul_of_one_le_of_one_le
  · norm_num
  all_goals
    apply le_trans _ (Complex.abs_im_le_norm _)
    norm_num
    first | exact hk | nlinarith [le_abs_self k.im,neg_le_abs k.im]

set_option maxHeartbeats 800000 in
theorem rest_lower (hk : 1 ≤ |k.im|) (f : Face) (j : ℕ) :
    1 ≤ ‖rest f k (root f k + j)‖ := by
  simp only [rest,norm_mul]
  repeat' apply one_le_mul_of_one_le_of_one_le
  · norm_num
  · exact leading hk
  all_goals
    apply le_trans _ (Complex.abs_im_le_norm _)
    cases f <;> norm_num [root,left,right,w₄,w₃,w₂]
  all_goals
    try linarith
  all_goals
    rw [le_abs] at hk ⊢
    rcases hk with h|h <;> first | left; linarith | right; linarith

theorem other (hk : 1 ≤ |k.im|) (f : Face) (j : ℕ) :
    1 ≤ ‖ind k (root f k + j + 1)‖ := by
  rw [factor f,show root f k + j + 1 = root f k + ((j+1:ℕ):ℂ) by push_cast;ring,
    norm_mul,add_sub_cancel_left]
  refine one_le_mul_of_one_le_of_one_le ?_ (rest_lower hk _ _)
  rw [Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos j

theorem lower (hk : 1 ≤ |k.im|) (f : Face) (n : ℕ) :
    1 ≤ ‖tailProd f n k (root f k)‖ := by
  rw [tailProd,norm_mul]
  refine one_le_mul_of_one_le_of_one_le (by simpa using rest_lower hk f 0) ?_
  unfold CommonDen.denom
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,norm_mul]
    exact one_le_mul_of_one_le_of_one_le ih (other hk f n)

end Cue.VerticalDen
