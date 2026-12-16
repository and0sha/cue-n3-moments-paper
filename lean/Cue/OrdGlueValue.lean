import Cue.OrdGlueSeries

/-! # Four-series representation and its error after N terms -/
noncomputable section
namespace Cue.OrdGlueValue
open BasisPhysical BasisModes BasisRoots Cone EdgeResidue ResidueParameter ResiduePhysical
open OrdGlueSeries OrdGlueBounds SeriesGrowth Filter Set
open scoped Topology

def combine (k : ℂ) (i : Bool) (t : ℝ) (u v w z : ℂ) :=
  u + (t:ℂ)^(-w₄ k)*v*amplitude i .triple k +
    (t:ℂ)^(-w₃ k)*w*amplitude i .radial k + (t:ℂ)^(-w₂ k)*z*amplitude i .pair k

def factor (k : ℂ) (i : Bool) :=
  1 + ‖amplitude i .triple k‖ + ‖amplitude i .radial k‖ + ‖amplitude i .pair k‖

variable {k : ℂ} {t : ℝ} {c : Family} {f g₄ g₃ g₂ : Seq} {v : Bool → Fin 6 → ℂ}

theorem regular (h : Normalized c) (hk : k ∈ domain)
    (hv : ∀ i, Realizes k c i (v i)) (i : Bool) (t : ℝ) :
    (pack h (sign i) (v i)).F₀ t = OrdGlueJet.part c (v false) (sign i*t) := by
  cases i
  · rw [OrdGlueJet.outward]
    simp [sign]
  · have he := congrFun (OrdGlue.same h hk (hv true) (hv false)) (-t)
    rw [OrdGlueJet.outward] at he
    simpa [sign] using he

theorem formula (h : Normalized c) (hk : k ∈ domain)
    (hv : ∀ i, Realizes k c i (v i)) (i : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Physical.original k (1+sign i*t) =
      combine k i t (OrdGlueJet.part c (v false) (sign i*t))
        (c 3 (sign i*t)) (c 4 (sign i*t)) (c 5 (sign i*t)) := by
  obtain ⟨h₄,h₃,h₂⟩ := BasisMoment.identified hk h (hv i)
  filter_upwards [expand h (hv i),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t he hp ht
  have hm : t ∈ Ioc (0:ℝ) 1 := ⟨hp,(show t < 1 from ht).le⟩
  rw [he,Frobenius.Expansion.physical]
  simp only [Frobenius.mode,indicator_of_mem hm,neg_zero,Complex.cpow_zero,one_mul,
    regular h hk hv i t]
  simp only [pack,combine,h₄,h₃,h₂,mul_assoc]

theorem error {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hk : -1 < k.re)
    (hf : Good C R f) (h₄ : Good C R g₄) (h₃ : Good C R g₃) (h₂ : Good C R g₂)
    (i : Bool) (ht : 0 < t) (hu : t ≤ 1/(2*R)) (N : ℕ) :
    ‖combine k i t (value f 1 (sign i*t)) (value g₄ 1 (sign i*t)) (value g₃ 1 (sign i*t))
        (value g₂ 1 (sign i*t)) -
      combine k i t (trunc f N (sign i*t)) (trunc g₄ N (sign i*t)) (trunc g₃ N (sign i*t))
        (trunc g₂ N (sign i*t))‖ ≤ 2*C*(R*t)^N * factor k i := by
  let E := 2*C*(R*t)^N
  let x := sign i*t
  have hb : t ≤ 1 := hu.trans (div_le_self zero_le_one (by linarith))
  have hs : |x| = t := by cases i <;> simp [x,sign,abs_of_pos ht]
  have htail {a : Seq} (ha : Good C R a) :
      ‖value a 1 x - trunc a N x‖ ≤ E := by
    simpa only [hs] using geometric hC (zero_lt_one.trans_le hR) ha (x := x) (hs.trans_le hu) N
  have hterm {a : Seq} (ha : Good C R a) (j : Fin 6) (A : ℂ) :
      ‖(t:ℂ)^(exponent k j)*value a 1 x*A -
        (t:ℂ)^(exponent k j)*trunc a N x*A‖ ≤ E*‖A‖ := by
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
      (OrdGlueTail.bounded hk ht hb j)).trans (htail ha)) (norm_nonneg _)
  unfold combine factor
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,mul_add,mul_add,mul_add,mul_one]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (htail hf)
    (hterm h₄ 3 _)) (hterm h₃ 4 _)) (hterm h₂ 5 _)

end Cue.OrdGlueValue
