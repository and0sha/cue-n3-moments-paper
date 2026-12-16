import Cue.VerticalShift

/-! # Polynomial bounds on the shifted integral, uniform on vertical strips -/
noncomputable section
namespace Cue.VerticalNumerator
open Filter Set MeasureTheory EdgeWeak EdgeFactors EdgeResidue VerticalTest
open scoped Topology

variable {a b B : ℝ}

theorem root_param (f : Face) : Parametric (root f) := by
  have hi : Parametric (fun k => k) := .par
  cases f
  · exact ((Parametric.const (-4)).mul hi).sub_const 9
  · exact ((Parametric.const (-3)).mul hi).sub_const 5
  · exact ((Parametric.const (-2)).mul hi).sub_const (5/2)

def major (a b : ℝ) (s : ℝ) :=
  ‖Physical.original a s‖ + ‖Physical.original b s‖ + ‖Physical.original (0:ℝ) s‖

theorem finite (i : Bool) (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (major a b) (I i) :=
  (((base i (k := a) ha).norm.add (base i (k := b) hb).norm).add
    (base i (k := (0:ℝ)) (by norm_num)).norm)

theorem shifted (i : Bool) {H : ℂ → ℝ → ℂ} (hH : Sep H) (hb : -1 < b) (B : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : ℂ, b ≤ k.re → k.re ≤ B →
      ∀ z : ℂ, 0 < z.re → ‖M i k z (H k)‖ ≤ C*(1+‖k‖)^N := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  let d := |B|+1
  have hd : B < d := (le_abs_self B).trans_lt (lt_add_one _)
  obtain ⟨D,N,hD,hH'⟩ := bound hH (isCompact_Icc (a := l i) (b := r i))
  let L := ∫ s in I i, major a d s
  have hp : 0 ≤ L := integral_nonneg fun s => by unfold major;positivity
  refine ⟨L*D,N,mul_nonneg hp hD,fun k hl hu z hz => ?_⟩
  have hag : ∀ᵐ s ∂volume.restrict (I i), WeylAE.Good s :=
    ae_restrict_of_ae_restrict_of_subset
      (show I i ⊆ Ioi 0 from fun _ hs => (pos _).trans hs.1) WeylAE.almost
  rw [mul_assoc]
  unfold L
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((finite i ha (show -1 < d by unfold d;linarith [abs_nonneg B])).mul_const _) ?_
  filter_upwards [ae i,hag] with s hs h
  simp only [norm_mul,major]
  exact mul_le_mul (EdgeJoint.moment_bound ha (ha'.trans_le hl) (hu.trans_lt hd) h)
    ((mul_le_of_le_one_left (norm_nonneg _) (wle hs hz)).trans
      (hH' k s (Ioo_subset_Icc_self hs))) (by positivity) (by positivity)

theorem bound_num (i : Bool) (f : Face) (hb : -1 < b) (B : ℝ) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : ℂ, b ≤ k.re → k.re ≤ B →
      0 < (root f k).re+n → ‖numerator i n k (root f k)‖ ≤ C*(1+‖k‖)^N := by
  obtain ⟨C,N,hC,h⟩ := shifted i
    (VerticalShift.shifted i ((root_param f).sub_const 1) (n+1)) hb B
  refine ⟨C,N,hC,fun k hl hu hn => h k hl hu (root f k-1+((n+1:ℕ):ℂ)) ?_⟩
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast
  linarith

end Cue.VerticalNumerator
