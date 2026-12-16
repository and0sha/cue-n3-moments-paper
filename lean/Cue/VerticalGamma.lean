import Cue.VerticalScale
import Cue.StepRate

/-! # Nonvanishing normalizers on the entire physical parameter domain
The interior rates are represented by gamma quotients with positive
arguments in real part, and vertical growth is polynomial. -/
noncomputable section
namespace Cue.VerticalGamma
open VerticalScale EdgeFactors StepRate ResiduePhysical

def scale : Face → ℂ → ℂ
  | .pair => family (1/4) 2 0 (3/4) 0 (5/4) (3/2)
  | .radial => family (3/2) (5/2) 0 (4/3) 0 (5/3) 3
  | .triple => family (16/9) 4 0 (7/4) 0 (9/4) (7/2)

theorem rate (f : Face) : Good (scale f) ∧
    ∀ z : ℂ, 0 < z.re → scale f z * den f z = scale f (z-1) * num true f z := by
  cases f
  · have hh := combine (r := 16/9) (a := 4) (b := 0) (c := 7/4) (d := 0) (e := 9/4) (u := 7/2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    refine ⟨hh.1,fun z hz => ?_⟩
    have ht := hh.2 z hz
    simp only [scale,den,num]
    push_cast at ht
    linear_combination 18 * ht
  · have hh := combine (r := 3/2) (a := 5/2) (b := 0) (c := 4/3) (d := 0) (e := 5/3) (u := 3)
      (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    refine ⟨hh.1,fun z hz => ?_⟩
    have ht := hh.2 z hz
    simp only [scale,den,num,sign,if_true,Complex.ofReal_neg,Complex.ofReal_one]
    push_cast at ht
    linear_combination 12 * ht
  · have hh := combine (r := 1/4) (a := 2) (b := 0) (c := 3/4) (d := 0) (e := 5/4) (u := 3/2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    refine ⟨hh.1,fun z hz => ?_⟩
    have ht := hh.2 z hz
    simp only [scale,den,num]
    push_cast at ht
    linear_combination 64 * ht

theorem normalizer (f : Face) : ∃ G : ℂ → ℂ,
    (∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z ∧ G z ≠ 0) ∧
    (∀ z : ℂ, 0 < z.re → G z * den f z = G (z-1) * num true f z) ∧
    (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖G z‖ ≤ C*(1+|z.im|)^N) := by
  obtain ⟨⟨ha,C,N,hC,hB⟩,h⟩ := rate f
  exact ⟨scale f,ha,h,C,N,hC,fun z hl hu _ => hB z hl hu⟩

end Cue.VerticalGamma
