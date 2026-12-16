import Cue.OrdEuler
import Cue.ResiduePhysical

/-! # Ordinary equations for the two one-sided variables -/
noncomputable section
namespace Cue.OrdFinal
open OrdBase ResiduePhysical Filter Set Complex
open scoped Topology

variable {k : ℂ} {s t : ℝ} {i : Bool}

theorem original (hs : 0 < s) (hk : Results.RegularCase k (-Real.log s)) :
    ContDiffAt ℝ 6 (Physical.original k) s ∧
      (∑ j ∈ Finset.range 7, q k j s * iteratedDeriv j (Physical.original k) s) = 0 := by
  obtain ⟨_,hd,_,he⟩ := Results.eq32 hk
  rw [neg_neg] at hd he
  have hc : ContDiffAt ℝ 6 (Physical.original k) s := by
    apply (hd.comp s (contDiffAt_id.log hs.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with u hu
    simp only [Function.comp_apply,Results.M,Real.exp_log (show 0 < u from hu)]
  refine ⟨hc,?_⟩
  have hf : ContDiffAt ℝ 6 (Physical.original k) (Real.exp (Real.log s)) := by
    rwa [Real.exp_log hs]
  unfold Results.M at he
  rw [OrdEuler.standard k hf,Real.exp_log hs] at he
  exact he

theorem reflection (i : Bool) (t : ℝ) (f : ℝ → ℂ) (j : ℕ) :
    (sign i:ℂ)^j * iteratedDeriv j (fun x => f (1+sign i*x)) t =
      iteratedDeriv j f (1+sign i*t) := by
  cases i
  · simp [sign,iteratedDeriv_comp_const_add]
  · simp only [sign,if_true,neg_one_mul,← sub_eq_add_neg,iteratedDeriv_comp_const_sub,
      real_smul,ofReal_pow,ofReal_neg,ofReal_one,← mul_assoc,← mul_pow]
    simp

theorem ray (i : Bool) (t : ℝ) (f : ℝ → ℂ)
    (hd : ContDiffAt ℝ 6 f (1+sign i*t))
    (he : (∑ j ∈ Finset.range 7, q k j (↑(1+sign i*t)) * iteratedDeriv j f (1+sign i*t)) = 0) :
    ContDiffAt ℝ 6 (fun x => f (1+sign i*x)) t ∧
      (∑ j ∈ Finset.range 7, q k j (↑(1+sign i*t)) * (sign i:ℂ)^j *
        iteratedDeriv j (fun x => f (1+sign i*x)) t) = 0 := by
  refine ⟨hd.comp t (f := fun x => 1+sign i*x) (by fun_prop),?_⟩
  simp only [mul_assoc,reflection]
  exact he

theorem physical (hk : 3 < k.re ∨ i = false) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ContDiffAt ℝ 6 (fun x => Physical.original k (1+sign i*x)) t ∧
      (∑ j ∈ Finset.range 7, q k j (↑(1+sign i*t)) * (sign i:ℂ)^j *
        iteratedDeriv j (fun x => Physical.original k (1+sign i*x)) t) = 0 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have hp : 0 < t := ht
  have hs : 0 < 1+sign i*t := by cases i <;> norm_num [sign] <;> linarith
  have hc : Results.RegularCase k (-Real.log (1+sign i*t)) := by
    rcases hk with h|rfl
    · exact .inl h
    · exact .inr (.inl (neg_neg_of_pos (Real.log_pos (by simp [sign,hp]))))
  exact ray i t _ (original hs hc).1 (original hs hc).2

end Cue.OrdFinal
