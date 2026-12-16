import Cue.VerticalDen
import Cue.VerticalNumerator

/-! # Polynomial vertical growth of each physical amplitude
One depth of the Mellin recurrence works for a whole vertical strip.
The proof does not use a model comparison or the connection formulas. -/
noncomputable section
namespace Cue.VerticalGrowth
open EdgeFactors ResidueParameter Cone

variable {b B : ℝ} {k : ℂ}

theorem depth (B : ℝ) : ∃ n : ℕ, ∀ f : Face, ∀ k : ℂ, k.re ≤ B → 0 < (root f k).re+n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*|B|+9)
  refine ⟨n,fun f k hk => ?_⟩
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith [le_abs_self B,abs_nonneg B]

theorem restrict_norm (hl : b ≤ k.re) (hu : k.re ≤ B) :
    1+‖k‖ ≤ (1+|b|+|B|)*(1+|k.im|) := by
  have hm : |k.re| ≤ |b|+|B| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self B,neg_le_abs b,abs_nonneg b,abs_nonneg B]
  nlinarith [Complex.norm_le_abs_re_add_abs_im k,abs_nonneg k.im,abs_nonneg b,abs_nonneg B]

theorem amplitude (i : Bool) (f : Face) (hb : -1 < b) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, b ≤ z.re → z.re ≤ B → 1 ≤ |z.im| →
      ‖EdgeResidue.amplitude i f z‖ ≤ C*(1+|z.im|)^N := by
  obtain ⟨n,hn⟩ := depth B
  obtain ⟨C,N,hC,h⟩ := VerticalNumerator.bound_num i f hb B n
  refine ⟨C*(1+|b|+|B|)^N,N,by positivity,fun z hl hu hi => ?_⟩
  have hz : z ∈ domain :=
    ⟨hb.trans_le hl,off_axis (fun he => by norm_num [he] at hi)⟩
  rw [EdgeResidue.amp_eq i hz.1 (hn f z hu) (nonzero f n hz),EdgeResidue.answer,norm_div]
  apply (div_le_self (norm_nonneg _) (VerticalDen.lower hi f n)).trans
  apply (h z hl hu (hn f z hu)).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (restrict_norm hl hu) N) hC

end Cue.VerticalGrowth
