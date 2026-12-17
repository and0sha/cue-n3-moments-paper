import Cue.AngleCubic

/-! # A global right inverse up to multiples of the cubic

The denominator is the sum of the squared norms of P and the angular
minors. This avoids partitions of unity on the torus. -/
noncomputable section
namespace Cue.AngleField
open ZeroLocus Torus Complex AngleSmooth AngleCubic
open scoped ContDiff ComplexConjugate

abbrev Vec := Fin 3 → Weight

def minor (R : ℝ → ℝ) (i j : Fin 3) (p : Point) :=
  AngleRank.det (dAngle i (P R) p) (dAngle j (P R) p)

def denom (R : ℝ → ℝ) (p : Point) :=
  P R p * conj (P R p) + ∑ i, ∑ j, minor R i j p * conj (minor R i j p)

def V (R : ℝ → ℝ) (i : Fin 3) (p : Point) :=
  (∑ j, 2 * conj (minor R i j p) * conj (dAngle j (P R) p)) / denom R p

def U (R : ℝ → ℝ) (i : Fin 3) (p : Point) := conj (V R i p)

def g (R : ℝ → ℝ) (p : Point) := conj (P R p) / denom R p

def act (Y : Vec) (W : Weight) (p : Point) := ∑ i, Y i p * dAngle i W p

variable {R : ℝ → ℝ}

theorem nz (h : Path R) (p : Point) : denom R p ≠ 0 := by
  intro he
  have he' := congrArg Complex.re he
  simp only [denom,mul_conj,add_re,ofReal_re,re_sum,zero_re] at he'
  have hn (i : Fin 3) : 0 ≤ ∑ j, normSq (minor R i j p) :=
    Finset.sum_nonneg fun _ _ => normSq_nonneg _
  have ha : 0 ≤ ∑ i, ∑ j, normSq (minor R i j p) :=
    Finset.sum_nonneg fun i _ => hn i
  have hp : normSq (P R p) = 0 := by linarith [normSq_nonneg (P R p)]
  apply transverse h p (normSq_eq_zero.mp hp)
  intro i j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
    (show (∑ i, ∑ j, normSq (minor R i j p)) = 0 by linarith) i (Finset.mem_univ i)
  exact normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => normSq_nonneg (minor R i j p))).mp hz j (Finset.mem_univ j))

theorem minor_nice (h : Path R) (i j : Fin 3) : Nice (minor R i j) :=
  (((nice h).angle i).mul ((nice h).angle j).star).sub
    (((nice h).angle j).mul ((nice h).angle i).star)

theorem denom_nice (h : Path R) : Nice (denom R) :=
  ((nice h).mul (nice h).star).add (AngleSmooth.sum fun i => AngleSmooth.sum fun j =>
    (minor_nice h i j).mul (minor_nice h i j).star)

theorem V_nice (h : Path R) (i : Fin 3) : Nice (V R i) :=
  (AngleSmooth.sum fun j => ((const 2).mul (minor_nice h i j).star).mul
    ((nice h).angle j).star).div (denom_nice h) (nz h)

theorem U_nice (h : Path R) (i : Fin 3) : Nice (U R i) := (V_nice h i).star

theorem g_nice (h : Path R) : Nice (g R) := (nice h).star.div (denom_nice h) (nz h)

theorem anti (R : ℝ → ℝ) (i j : Fin 3) (p : Point) : minor R j i p = -minor R i j p := by
  unfold minor AngleRank.det
  ring

theorem symm (F : Fin 3 → Fin 3 → ℂ) :
    2 * ∑ i, ∑ j, F i j = ∑ i, ∑ j, (F i j + F j i) := by
  simp only [Finset.sum_add_distrib,two_mul]
  congr 1
  exact Finset.sum_comm

theorem first (h : Path R) (p : Point) : act (V R) (P R) p = 1 - g R p * P R p := by
  have he : ∑ i, (∑ j, 2 * conj (minor R i j p) * conj (dAngle j (P R) p)) * dAngle i (P R) p =
      ∑ i, ∑ j, minor R i j p * conj (minor R i j p) := by
    simp only [Finset.sum_mul]
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [symm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [anti R i j,map_neg]
    generalize he : conj (minor R i j p) = m
    unfold minor AngleRank.det
    ring
  simp only [act,V,div_mul_eq_mul_div,← Finset.sum_div,he,g]
  field_simp [nz h p]
  unfold denom
  ring

theorem second (h : Path R) (p : Point) :
    act (V R) (fun q => conj (P R q)) p = 0 := by
  simp only [act,V,ang_star (nice h),div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  refine div_eq_zero_iff.mpr (.inl ?_)
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [symm,mul_zero]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [anti R i j,map_neg]
  ring

theorem third (h : Path R) (p : Point) : act (U R) (P R) p = 0 := by
  have he := congrArg (starRingEnd ℂ) (second h p)
  simpa only [act,U,ang_star (nice h),map_sum,map_mul,starRingEnd_self_apply,map_zero] using he

theorem fourth (h : Path R) (p : Point) :
    act (U R) (fun q => conj (P R q)) p = 1 - conj (g R p) * conj (P R p) := by
  simpa only [act,U,ang_star (nice h),map_sum,map_mul,map_sub,map_one]
    using congrArg (starRingEnd ℂ) (first h p)

end Cue.AngleField
