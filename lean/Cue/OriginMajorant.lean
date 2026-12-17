import Cue.OriginRecurrence

/-! # A majorant without division by an indicial factor

A positive record of ‖Aₙ‖ qⁿ can occur only at bounded n. In particular
the estimate also works when one of the low-order indicial roots is an
integer. The coefficient of order n itself is included in the majorant. -/
noncomputable section
namespace Cue.OriginMajorant
open Complex Filter Set OriginNormal OriginTaylor OriginRecurrence

variable {q R C M : ℝ} {k : ℂ} {n j l : ℕ}

theorem geom (hq : 0 < q) (hr : q < R) (n : ℕ) :
    ∑ l ∈ Finset.range (n+1), (q/R)^l ≤ (1-q/R)⁻¹ := by
  have hR := hq.trans hr
  have hs := hasSum_geometric_of_lt_one (by positivity : 0 ≤ q/R) ((div_lt_one hR).mpr hr)
  exact (hs.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq hs.tsum_eq

theorem degree (hn : 2 ≤ n) (hj : j < 6) (l : ℕ) :
    ‖((↑(n-l):ℂ)/2)^j‖ ≤ ((n:ℝ)/2)^5 := by
  rw [norm_pow,norm_div,norm_natCast]
  norm_num only [norm_ofNat]
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact (pow_le_pow_left₀ (by positivity) (b := (n:ℝ)/2)
    (by gcongr;exact Nat.sub_le n l) j).trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem term (h : Bounds k R C) (hq : 0 < q) (hn : 2 ≤ n) (hj : j < 6) (hl : l ≤ n)
    (hm : ∀ m ≤ n, ‖A k m‖ * q^m ≤ M) :
    ‖b (B k j) l * (((↑(n-l):ℂ)/2)^j * A k (n-l))‖ * q^n ≤
      C * (((n:ℝ)/2)^5 * M) * (q/R)^l := by
  have hR := h.pos
  have hb : ‖b (B k j) l‖ * R^l ≤ C := h.cauchy hj l
  have hd := degree hn hj l
  have ha := hm (n-l) (Nat.sub_le _ _)
  have hc : 0 < C := by linarith [h.one]
  have hM := le_trans (by positivity) ha
  calc
    _ = (‖b (B k j) l‖ * R^l) *
        (‖((↑(n-l):ℂ)/2)^j‖ * (‖A k (n-l)‖ * q^(n-l))) * (q/R)^l := by
      rw [norm_mul,norm_mul,div_pow q R,pow_sub₀ q hq.ne' hl]
      field_simp
    _ ≤ _ := by gcongr

theorem row (h : Bounds k R C) (hq : 0 < q) (hr : q < R) (hn : 2 ≤ n) (hj : j < 6)
    (hm : ∀ m ≤ n, ‖A k m‖ * q^m ≤ M) :
    ‖convolution k (A k) j n‖ * q^n ≤ C * (((n:ℝ)/2)^5 * M) * (1-q/R)⁻¹ := by
  have hc : 0 < C := by linarith [h.one]
  have hM : 0 ≤ M := le_trans (by positivity) (hm n le_rfl)
  unfold convolution
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ q^n)).trans ?_
  rw [Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom hq hr n)
    (by positivity : 0 ≤ C * (((n:ℝ)/2)^5 * M)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => term h hq hn hj (by simpa using hl) hm

theorem record (h : Bounds k R C) (hq : 0 < q) (hr : q < R) (hn : 2 ≤ n)
    (hp : 0 < ‖A k n‖ * q^n) (hm : ∀ m ≤ n, ‖A k m‖ * q^m ≤ ‖A k n‖ * q^n) :
    (n:ℝ) ≤ 12 * C * (1-q/R)⁻¹ := by
  let M := ‖A k n‖ * q^n
  have hM : 0 < M := hp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n:ℝ)/2 := by linarith
  have hle : ((n:ℝ)/2)^6 * M ≤ 6 * (C * (((n:ℝ)/2)^5 * M) * (1-q/R)⁻¹) := by
    calc
      _ = ‖((n:ℂ)/2)^6 * A k n‖ * q^n := by
        simp only [M,norm_mul,norm_pow,norm_div,norm_natCast,norm_ofNat,mul_assoc]
      _ ≤ _ := by
        rw [recurrence h]
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ q^n)).trans ?_
        rw [Finset.sum_mul]
        have hh := Finset.sum_le_card_nsmul (Finset.range 6)
          (fun j => ‖convolution k (A k) j n‖ * q^n) _
          (fun j hj => row h hq hr hn (Finset.mem_range.mp hj) hm)
        simpa only [Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] using hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)/2)^5 * M)
  linear_combination 2 * hle

theorem apply_bound (h : Bounds k R C) (hq : 0 < q) (hr : q < R) {N : ℕ}
    (hN : max 2 (12 * C * (1-q/R)⁻¹) < (N:ℝ)) (hM : 0 ≤ M)
    (hi : ∀ m < N, ‖A k m‖ * q^m ≤ M) (n : ℕ) : ‖A k n‖ * q^n ≤ M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact hi _ hn
    have hx := lt_of_lt_of_le hN (show (N:ℝ) ≤ n by exact_mod_cast le_of_not_gt hn)
    obtain ⟨h₂,ht⟩ := max_lt_iff.mp hx
    by_contra! hbad
    have hn' : 2 ≤ n := by exact_mod_cast h₂.le
    refine not_le.mpr ht (record h hq hr hn' (hM.trans_lt hbad) ?_)
    intro m hm
    rcases hm.eq_or_lt with rfl | hmn
    · exact le_rfl
    · exact (ih _ hmn).trans hbad.le

end Cue.OriginMajorant
