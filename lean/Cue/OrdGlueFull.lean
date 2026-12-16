import Cue.OrdGlueValue
import Cue.PrincipalPart

/-! # A common Taylor series and three normalized singular series

All four series converge on a common two-sided interval. The same
coefficient and error estimates hold for either side and every N.
The three multiplying constants in `combine` are the Mellin residues
of the actual moment. The ordinary poles cancel with alternating signs. -/
noncomputable section
namespace Cue.OrdGlueFull
open BasisPhysical BasisModes BasisRoots Cone ResidueParameter ResiduePhysical PrincipalPart
open OrdGlueSeries OrdGlueBounds OrdGlueValue SeriesGrowth Filter Set
open scoped Topology

variable {k : ℂ}

/-- One set of four series and a single geometric bound for the two
physical expansions. The polynomial truncations use degrees below N. -/
theorem both (hk : k ∈ domain) :
    ∃ (f g₄ g₃ g₂ : Seq) (C R : ℝ), 0 ≤ C ∧ 1 ≤ R ∧
      g₄ 0 = 1 ∧ g₃ 0 = 1 ∧ g₂ 0 = 1 ∧
      Good C R f ∧ Good C R g₄ ∧ Good C R g₃ ∧ Good C R g₂ ∧
      ∀ i : Bool, ∀ t : ℝ, 0 < t → t ≤ 1/(2*R) →
        Physical.original k (1+sign i*t) =
          combine k i t (value f 1 (sign i*t)) (value g₄ 1 (sign i*t))
            (value g₃ 1 (sign i*t)) (value g₂ 1 (sign i*t)) ∧
        ∀ N : ℕ, ‖Physical.original k (1+sign i*t) -
          combine k i t (trunc f N (sign i*t)) (trunc g₄ N (sign i*t))
            (trunc g₃ N (sign i*t)) (trunc g₂ N (sign i*t))‖ ≤
              2*C*(R*t)^N * factor k i := by
  obtain ⟨c,v,h,hv⟩ := BasisMoment.both hk
  let P (t : ℝ) := ∀ i : Bool, 0 < t → Physical.original k (1+sign i*t) =
    combine k i t (OrdGlueJet.part c (v false) (sign i*t))
      (c 3 (sign i*t)) (c 4 (sign i*t)) (c 5 (sign i*t))
  have hp : ∀ᶠ x in 𝓝 0, P x :=
    eventually_all.mpr (fun i => eventually_nhdsWithin_iff.mp
      (formula h hk (v := v) (fun j => (hv j).1) i))
  obtain ⟨a,D,R,he,hm⟩ := common h P hp
  let C := max D (D*‖v false 0‖ + D*‖v false 1‖ + D*‖v false 2‖)
  have hC : 0 ≤ C := he.nonneg.trans (le_max_left _ _)
  have hg (j : Fin 6) : Good C R (a j) :=
    (base he j).bound.mono he.radius (le_max_left _ _)
  have hr := OrdGlueSeries.regular he (v false)
  have hf : Good C R (OrdGlueSeries.ordinary a (v false)) :=
    hr.bound.mono he.radius (le_max_right _ _)
  refine ⟨_,_,_,_,C,R,hC,he.radius,he.initial 3,he.initial 4,he.initial 5,
    hf,hg 3,hg 4,hg 5,?_⟩
  intro i t ht hu
  have hs : |sign i*t| ≤ 1/(2*R) := by cases i <;> simpa [sign,abs_of_pos ht] using hu
  have hx := hm t (by rwa [abs_of_pos ht]) i ht
  rw [hr.eq hs,he.value _ hs 3,he.value _ hs 4,he.value _ hs 5] at hx
  refine ⟨hx,?_⟩
  intro N
  rw [hx]
  exact error hC he.radius hk.1 hf (hg 3) (hg 4) (hg 5) i ht hu N

/-- Cancellation includes every negative integer, even where the
cleared Mellin equation produces spurious higher multiplicities. -/
theorem ordinary (hk : k ∈ domain) (j : ℕ) :
    Regular (-(j:ℂ)) (fun w => EdgeMellin.transform true k w -
      (-1:ℂ)^j * EdgeMellin.transform false k w) := by
  obtain ⟨c,v,h,hv⟩ := BasisMoment.both hk
  have hl := SeriesMatchAll.residue hk (expand h (hv true).1) j
  have hr := SeriesMatchAll.residue hk (expand h (hv false).1) j
  have he := OrdGlue.same h hk (hv true).1 (hv false).1
  have hd := congrArg (fun f : ℝ → ℂ => iteratedDeriv j f 0) he
  simp only [iteratedDeriv_comp_neg,neg_zero,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one] at hd
  apply (iff_zero (PrincipalPart.sub hl (scale hr ((-1:ℂ)^j)))).mpr
  rw [← hd,← mul_div_assoc,← mul_assoc,← mul_pow]
  simp

end Cue.OrdGlueFull
