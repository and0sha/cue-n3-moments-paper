import Cue.BasisPhysical

/-! # Quantitative truncation of the ordinary power series

One pair of constants and one interval work for all six amplitudes
and all truncation orders. The omitted tail starts at order N. -/
noncomputable section
namespace Cue.OrdGlueBounds
open SeriesGrowth BasisRoots BasisModes Filter Set
open scoped Topology

abbrev Coeff := Fin 6 → ℕ → ℂ

def trunc (a : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.range N, a n * (x:ℂ)^n

theorem geometric {a : ℕ → ℂ} {C R x : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ n, ‖a n‖ ≤ C * R^n) (hx : |x| ≤ 1/(2*R)) (N : ℕ) :
    ‖value a 1 x - trunc a N x‖ ≤ 2*C*(R*|x|)^N := by
  have hd : R*|x| ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  have hn (n : ℕ) : ‖a n * (x:ℂ)^n‖ ≤ C*(R*|x|)^n := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)
  have hh (m : ℕ) : ‖a (m+N) * (x:ℂ)^(m+N)‖ ≤ C*(R*|x|)^N * (1/2:ℝ)^m := by
    refine (hn _).trans ?_
    rw [pow_add,mul_comm ((R*|x|)^m),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
  have hs := Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (by positivity : 0 ≤ R*|x|) (hd.trans_lt (by norm_num))).mul_left C) hn
  simp only [value,SeriesGrowth.x,Complex.ofReal_one,one_mul,trunc]
  rw [← hs.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (C*(R*|x|)^N)
  exact (tsum_of_norm_bounded hg hh).trans_eq (by ring)

structure Estimates (c : Family) (a : Coeff) (C R : ℝ) : Prop where
  nonneg : 0 ≤ C
  radius : 1 ≤ R
  initial : ∀ j, a j 0 = 1
  coeff : ∀ j n, ‖a j n‖ ≤ C * R^n
  value : ∀ x : ℝ, |x| ≤ 1/(2*R) → ∀ j, c j x = SeriesGrowth.value (a j) 1 x

variable {c : Family} {a : Coeff} {C R : ℝ}

theorem Estimates.tail (h : Estimates c a C R) (j : Fin 6) (N : ℕ)
    {x : ℝ} (hx : |x| ≤ 1/(2*R)) :
    ‖c j x - trunc (a j) N x‖ ≤ 2*C*(R*|x|)^N := by
  rw [h.value x hx j]
  exact geometric h.nonneg (zero_lt_one.trans_le h.radius) (h.coeff j) hx N

theorem common (h : Normalized c) (P : ℝ → Prop) (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∃ a C R, Estimates c a C R ∧ ∀ x : ℝ, |x| ≤ 1/(2*R) → P x := by
  choose a ha he using h.2.2
  choose A B hA hB hb using (show ∀ j, ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ n : ℕ, ‖a j n‖ ≤ C * R^n from ha)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ A Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ B Finset.univ_nonempty
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), P x ∧ ∀ j, c j x = value (a j) 1 x :=
    hp.and (eventually_all.mpr he)
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp ht
  let R := max (max 1 (B j)) (1/δ)
  have hr : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hpos := zero_lt_one.trans_le hr
  have hm {x : ℝ} (hx : |x| ≤ 1/(2*R)) : dist x 0 < δ := by
    rw [Real.dist_eq,sub_zero]
    have hl : 1/δ ≤ R := le_max_right _ _
    rw [div_le_iff₀ hδ] at hl
    exact hx.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨a,A i,R,⟨hA i,hr,?_,?_,fun _ hx => (hsub (hm hx)).2⟩,
    fun _ hx => (hsub (hm hx)).1⟩
  · intro m
    rw [← zero (a m) 1,← (he m).eq_of_nhds,h.2.1]
  intro m n
  have hle : B m ≤ R := (hj m (Finset.mem_univ m)).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  exact (hb m n).trans (mul_le_mul (hi m (Finset.mem_univ m))
    (pow_le_pow_left₀ (hB m).le hle n) (pow_nonneg (hB m).le n) (hA i))

end Cue.OrdGlueBounds
