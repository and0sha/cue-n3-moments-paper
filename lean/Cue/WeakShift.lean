import Cue.ShiftTests

/-! The formal transpose in log coordinates and the analytic
lowering identity before polynomial elimination. -/

noncomputable section
namespace Cue.WeakShift
open DualPoly Lowering TestFamily WeakParts DownField ZeroLocus Torus Input
open scoped ContDiff Topology
variable {l r : ℝ} {φ : ℝ → ℂ} {k : ℂ}

theorem transpose (k : ℂ) (q : Poly) (hf : ContDiff ℝ ∞ φ) (t : ℝ) :
    adjoint (fun x => coeff k q x * φ x) (k-1) t =
      ∑ j ∈ Finset.range 7, coeff k (column q j) t * iteratedDeriv j φ t := by
  unfold adjoint
  simp only [column_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := (p_smooth (k-1) i).mul (smooth k q)
  have hh : (fun x : ℝ => Gauge.p (k-1) i (Complex.exp x) * (coeff k q x * φ x)) =
      fun x : ℝ => φ x * (Gauge.p (k-1) i (Complex.exp x) * coeff k q x) :=
    funext fun x => by ring
  rw [hh, iteratedDeriv_fun_mul ((hf.of_le (show (i:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr (show (i:ℕ∞) ≤ ⊤ from le_top))).contDiffAt)
    ((hp.of_le (show (i:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr (show (i:ℕ∞) ≤ ⊤ from le_top))).contDiffAt), Finset.mul_sum]
  symm
  refine (Finset.sum_subset (Finset.range_mono (show i+1 ≤ 7 from Finset.mem_range.mp hi)) ?_).symm.trans ?_
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (show i < j by omega)]
  · apply Finset.sum_congr rfl
    intro j _
    ring

def raw (k : ℂ) := integrate (weight k)

def upTest (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) :=
  ∑ i ∈ Finset.range 6, (-1:ℂ)^i *
    iteratedDeriv i (fun x => coeff k dn.tail[i]! x * φ x) t

theorem weak (hk : 3 < (k-1).re) (h : Test l r φ) :
    9 * dm k * (∫ t in l..r, raw (k-1) t * (coeff k dn[0]! t * φ t)) =
      dm k * ∫ t in l..r, raw k t * upTest k φ t := by
  have hk' : 3 < k.re := by simp only [Complex.sub_re,Complex.one_re] at hk; linarith
  have hf : ContDiff ℝ 6 (raw k) := weight_integral_contDiff hk'
  have hs (i : ℕ) := smooth k dn.tail[i]!
  have hj (i : ℕ) (hi : i ∈ Finset.range 6) : i ≤ 6 := (Finset.mem_range.mp hi).le
  simp only [upTest, Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · have he : (∑ i ∈ Finset.range 6, ∫ t in l..r, raw k t *
        ((-1:ℂ)^i * iteratedDeriv i (fun x => coeff k dn.tail[i]! x * φ x) t)) =
        ∑ i ∈ Finset.range 6, ∫ t in l..r, coeff k dn.tail[i]! t * φ t * iteratedDeriv i (raw k) t :=
      Finset.sum_congr rfl fun i hi => parts_product (hj i hi) hf (hs i) h.1 h.2.1 h.2.2
    rw [he, ← intervalIntegral.integral_finset_sum]
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      have hw := congrArg (fun z : ℂ => z * φ t) (shift hk t)
      dsimp only at hw
      rw [mul_assoc (dm k), Finset.sum_mul] at hw
      simpa only [raw, mul_assoc, mul_comm, mul_left_comm] using hw
    · intro i hi
      exact (((hs i).continuous.mul h.1.continuous).mul
        (hf.continuous_iteratedDeriv i (by exact_mod_cast hj i hi))).intervalIntegrable l r
  · intro i _
    exact (hf.continuous.mul (continuous_const.mul
      ((contDiff_iff_iteratedDeriv.mp ((hs i).mul h.1)).1 i le_top))).intervalIntegrable l r

end Cue.WeakShift
