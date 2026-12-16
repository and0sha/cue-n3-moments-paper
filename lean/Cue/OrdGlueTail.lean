import Cue.OrdGlueBounds

/-! # Uniform truncation error for the two physical expansions -/
noncomputable section
namespace Cue.OrdGlueTail
open OrdGlueBounds BasisRoots BasisModes BasisPhysical ResiduePhysical Filter
open scoped Topology

def partialSum (k : ℂ) (a : Coeff) (i : Bool) (v : Fin 6 → ℂ) (N : ℕ) (t : ℝ) :=
  ∑ j, (t:ℂ)^(exponent k j) * trunc (a j) N (sign i*t) * v j

variable {k : ℂ} {c : Family} {t : ℝ}

theorem bounded (hk : -1 < k.re) (ht : 0 < t) (hu : t ≤ 1) (j : Fin 6) :
    ‖(t:ℂ)^(exponent k j)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  apply Real.rpow_le_one ht.le hu
  fin_cases j <;> norm_num [exponent,Cone.w₄,Cone.w₃,Cone.w₂] <;> linarith

theorem both (h : Normalized c) (hk : -1 < k.re) (v : Bool → Fin 6 → ℂ)
    (hv : ∀ i, Realizes k c i (v i)) :
    ∃ a C R, Estimates c a C R ∧
      ∀ (i : Bool) (t : ℝ), 0 < t → t ≤ 1/(2*R) → ∀ N : ℕ,
        ‖Physical.original k (1+sign i*t) - partialSum k a i (v i) N t‖ ≤
          2*C*(R*t)^N * ∑ j, ‖v i j‖ := by
  let P (x : ℝ) := ∀ i : Bool, 0 < x →
    Physical.original k (1+sign i*x) = ∑ j, table k c (sign i) j x * v i j
  have hp : ∀ᶠ x in 𝓝 0, P x :=
    eventually_all.mpr (fun i => eventually_nhdsWithin_iff.mp (hv i))
  obtain ⟨a,C,R,he,hm⟩ := common h P hp
  refine ⟨a,C,R,he,?_⟩
  intro i x hx hu N
  have hb : x ≤ 1 := hu.trans (div_le_self zero_le_one (by linarith [he.radius]))
  have hs : |sign i*x| = x := by cases i <;> simp [sign,abs_of_pos hx]
  rw [hm x (by rwa [abs_of_pos hx]) i hx,partialSum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  have ht := he.tail j N (x := sign i*x) (by rwa [hs])
  rw [hs] at ht
  unfold table
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) (bounded hk hx hb j)).trans ht) (norm_nonneg _)

end Cue.OrdGlueTail
