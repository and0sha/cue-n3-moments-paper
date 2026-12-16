import Cue.PairNextJac
import Cue.PairNextDisk
import Cue.InnerTaylor

/-! # Taylor subtraction under a fixed singular factor

The parameter set is compact. The transverse factor |z|^(2k) need
not be bounded. All coefficients are integrable even for negative
real part of k in the full half-plane of local convergence. -/
noncomputable section
namespace Cue.PairNextTaylor

open Set Filter Metric MeasureTheory MixedTaylor PairNextJac
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E × ℂ → ℂ} {K : Set E} {R : ℝ} {k : ℂ}

def jet (F : ℝ × E × ℂ → ℂ) (j : ℕ) (p : E) (z : ℂ) :=
  (D ((1,0) : ℝ × E × ℂ))^[j] F (0,p,z)

def term (F : ℝ × E × ℂ → ℂ) (k : ℂ) (R : ℝ) (p : E) (j : ℕ) :=
  ∫ z in closedBall 0 R, jet F j p z * PairNextJac.pow k z

def approx (F : ℝ × E × ℂ → ℂ) (k : ℂ) (R : ℝ) (p : E) (N : ℕ) (q : ℝ) :=
  ∑ j ∈ Finset.range N, coeff j q * term F k R p j

def density (F : ℝ × E × ℂ → ℂ) (k : ℂ) (p : E) (q : ℝ) (z : ℂ) :=
  F (q,p,z) * PairNextJac.pow k z

/-- A common q interval for every parameter p of the compact set. -/
theorem uniform (hK : IsCompact K) (hR : 0 < R) (hk : -1 < k.re)
    (hF : ∀ p ∈ K, ∀ z ∈ closedBall (0:ℂ) R, ContDiffAt ℝ ∞ F (0,p,z)) (N : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ p ∈ K,
      (∀ j : ℕ, IntegrableOn (fun z => jet F j p z * PairNextJac.pow k z) (closedBall 0 R)) ∧
      ∀ q ∈ Icc 0 δ, IntegrableOn (density F k p q) (closedBall 0 R) ∧
      ‖(∫ z in closedBall 0 R, density F k p q z) - approx F k R p N q‖ ≤ M*q^N := by
  let S := closedBall (0:ℂ) R
  have hc : IsCompact S := isCompact_closedBall _ _
  have hD : IntegrableOn (PairNextJac.pow k) S := PairNextDisk.integrable hk hR
  have hs : ∀ x ∈ K ×ˢ S, ContDiffAt ℝ ∞ F (0,x) := fun x hx => hF _ hx.1 _ hx.2
  obtain ⟨δ,M,hδ,hM,hj,hb⟩ := InnerTaylor.uniform (hK.prod hc) hs N
  obtain ⟨ε,hε,hc'⟩ := InnerTaylor.tube (K := K ×ˢ S) (U := fun x => ContDiffAt ℝ 1 F x)
    (hK.prod hc) (fun x hx => ((hs x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  let B := ∫ z in S, ‖PairNextJac.pow k z‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨min δ ε,M*B,lt_min hδ hε,mul_nonneg hM hB,fun p hp => ?_⟩
  have ht (j : ℕ) : IntegrableOn (fun z => jet F j p z * PairNextJac.pow k z) S := by
    have hjet : ContinuousOn (jet F j p) S :=
      (hj j).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hp,hz⟩)
    exact hD.continuousOn_mul hjet hc
  refine ⟨ht,fun q hq => ?_⟩
  have hq' : q ∈ Icc (0:ℝ) ε := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  have hfc : ContinuousOn (fun z => F (q,p,z)) S := by
    intro z hz
    have hh : ContinuousAt (fun z : ℂ => (q,p,z)) z := by fun_prop
    exact ((hc' (p,z) ⟨hp,hz⟩ q hq').continuousAt.comp
      (f := fun z : ℂ => (q,p,z)) hh).continuousWithinAt
  have hi : IntegrableOn (density F k p q) S := hD.continuousOn_mul hfc hc
  let U := fun j z => coeff j q * (jet F j p z * PairNextJac.pow k z)
  have hu (j : ℕ) (_ : j ∈ Finset.range N) : IntegrableOn (U j) S := (ht j).const_mul _
  have he : approx F k R p N q = ∫ z in S, ∑ j ∈ Finset.range N, U j z := by
    rw [integral_finset_sum _ hu]
    exact Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)
  refine ⟨hi,?_⟩
  rw [he, ← integral_sub hi (integrable_finset_sum _ hu)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hi.sub (integrable_finset_sum _ hu)).norm (hD.norm.const_mul (M*q^N)) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    have hx := hb (p,z) ⟨hp,hz⟩ q ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
    change ‖F (q,p,z) * PairNextJac.pow k z - ∑ j ∈ Finset.range N, U j z‖ ≤ _
    simp only [U,← mul_assoc,← Finset.sum_mul,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · rw [integral_const_mul]
    unfold B
    ring

end Cue.PairNextTaylor
