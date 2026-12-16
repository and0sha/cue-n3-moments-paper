import Cue.PositiveMellin

/-! # A real lower bound forces a genuine Mellin pole -/
noncomputable section
namespace Cue.PositiveDiverge
open MeasureTheory Set Filter EdgeWeak ResiduePhysical PositiveMellin
open scoped Topology

def Growth (b p : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    C * t ^ (-p) ≤ (Physical.original (b:ℂ) (1+t)).re

theorem diverge {b p : ℝ} (hg : Growth b p) :
    ¬ IntegrableOn (fun s => P s ^ (p-16) * V b s) (I false) := by
  intro hi
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hg.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))))
  change 0 < δ at hδ
  let f (s : ℝ) := P s ^ (p-16) * V b s
  have hu : Integrable (fun t => (I false).indicator f (1+t)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi |>.comp_add_left 1
  have ha : IntegrableOn (fun t => t ^ (-1:ℝ)) (Ioo 0 δ) := by
    apply (hu.integrableOn.div_const C).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h₁ := (hd ht).1
    have h₂ : t < 1/4 := (hd ht).2
    have h₀ := ht.1
    have hs : 1+t ∈ I false := by
      norm_num [I,l,r,endpt,sign]
      constructor <;> linarith
    rw [indicator_of_mem hs]
    simp only [f,V_eq b hs,show P (1+t) = t by simp [P,EdgeSeq.t,sign],
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4*t),mul_one]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h₀.le _),le_div_iff₀ hC]
    calc
      _ = t ^ (p-16) * (C * t ^ (-p) * t ^ (15:ℝ)) := by
        rw [mul_assoc C,← Real.rpow_add h₀,mul_left_comm _ C,← Real.rpow_add h₀,
          show p-16+(-p+15) = -1 by ring,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg h₀.le _)) (Real.rpow_nonneg h₀.le _)
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp ha)

end Cue.PositiveDiverge
