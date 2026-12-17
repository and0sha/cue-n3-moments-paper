import Cue.ExteriorIdentification

/-! # Absolute exterior series and the weighted truncation bound

For large negative Re k one cannot discard the norms of the complex powers. -/
noncomputable section
namespace Cue.ExteriorSeries
open Cone EdgeFactors BasisModes BasisPhysical BasisRoots Filter Set
open ExteriorGerm ExteriorIdentification CompleteAbsolute Mellin AbsoluteSecond
open OrdGlueSeries OrdGlueBounds StepExpansion
open scoped Topology

variable {k : ℂ} {t : ℝ} {c : Family} {v : Fin 6 → ℂ}

def combine (k : ℂ) (t : ℝ) (u x y z : ℂ) :=
  u + (t:ℂ)^(-w₄ k)*x*firstExterior k + (t:ℂ)^(-w₃ k)*y*secondExterior k +
    (t:ℂ)^(-w₂ k)*z*thirdExterior k

def weight (k : ℂ) (t : ℝ) :=
  1 + t^(-(w₄ k).re)*‖firstExterior k‖ + t^(-(w₃ k).re)*‖secondExterior k‖ +
    t^(-(w₂ k).re)*‖thirdExterior k‖

theorem coordinates (hk : Nonresonant k) (h : Normalized c) (hm : Matches k (pack h 1 v)) :
    v 3 = firstExterior k ∧ v 4 = secondExterior k ∧ v 5 = thirdExterior k := by
  have H := coefficient_eq hk hm
  simpa only [ExteriorMellin.coefficient,pack,one_mul,h.2.1,exterior] using
    And.intro (H .triple) (And.intro (H .radial) (H .pair))

theorem formula (hk : Nonresonant k) (h : Normalized c) (hm : Matches k (pack h 1 v)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Physical.original k (1+t) =
      combine k t (OrdGlueJet.part c v t) (c 3 t) (c 4 t) (c 5 t) := by
  obtain ⟨h₄,h₃,h₂⟩ := coordinates hk h hm
  filter_upwards [hm,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t he hp ht
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hp,(show t < 1 from ht).le⟩
  rw [he,Frobenius.Expansion.physical]
  simp only [Frobenius.mode,indicator_of_mem ht',neg_zero,Complex.cpow_zero,one_mul,
    pack,combine,h₄,h₃,h₂,mul_assoc,OrdGlueJet.part]

theorem error {C R : ℝ} {f g₄ g₃ g₂ : Seq} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hf : Good C R f) (h₄ : Good C R g₄) (h₃ : Good C R g₃) (h₂ : Good C R g₂)
    (k : ℂ) (ht : 0 < t) (hu : t ≤ 1/(2*R)) (N : ℕ) :
    ‖combine k t (series f t) (series g₄ t) (series g₃ t) (series g₂ t) -
      combine k t (trunc f N t) (trunc g₄ N t) (trunc g₃ N t) (trunc g₂ N t)‖ ≤
      2*C*(R*t)^N * weight k t := by
  let E := 2*C*(R*t)^N
  have htail {a : Seq} (ha : Good C R a) : ‖series a t - trunc a N t‖ ≤ E := by
    simpa only [real_value,abs_of_pos ht] using geometric hC (zero_lt_one.trans_le hR) ha
      (x := t) (by rwa [abs_of_pos ht]) N
  have hterm {a : Seq} (ha : Good C R a) (p A : ℂ) :
      ‖(t:ℂ)^(-p)*series a t*A - (t:ℂ)^(-p)*trunc a N t*A‖ ≤
        E*(t^(-p.re)*‖A‖) := by
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.neg_re,mul_comm (t^(-p.re)),← mul_assoc E]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (htail ha)
      (by positivity)) (norm_nonneg _)
  unfold combine weight
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,mul_add,mul_add,mul_add,mul_one]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (htail hf)
    (hterm h₄ _ _)) (hterm h₃ _ _)) (hterm h₂ _ _)

end Cue.ExteriorSeries
