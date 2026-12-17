import Cue.ExteriorMaximum
import Cue.ExteriorMerged

/-! # Absolute exterior normalizations from the original moment

Theorems for a fixed finite interval have just the positive interval
length as input besides the complex parameter. Each branch is described
by the actual residue where separated and by its parameter germ in
general. The finite principal part belongs to the whole moment.
At a coincidence its coefficients need not be separate branch values. -/
noncomputable section
namespace Cue.ExteriorCertificate
open Filter EdgeFactors CompleteAbsolute AbsoluteForm ExteriorSeparate
open Endpoint PrincipalPart ExteriorOrders ExteriorCircle ExteriorRaw
open ExteriorSpectrum ExteriorPoles AbsoluteInterval
open scoped Topology

def Branch (R : ℝ) (k : ℂ) (f : Face) : Prop :=
  (Isolated f k →
    HasResidue (ExteriorRaw.raw R k) (root f k) (B f k) ∧
    (Regular (root f k) (ExteriorRaw.raw R k) ↔ P f k = 0) ∧
    Tendsto (exterior f) (𝓝[≠] k) (𝓝 (B f k))) ∧
  (∀ᶠ z in 𝓝[≠] k, HasResidue (ExteriorRaw.raw R z) (root f z) (exterior f z)) ∧
  MeromorphicAt (exterior f) k ∧ -1 ≤ (term f k).order ∧
  meromorphicOrderAt (exterior f) k = ((term f k).order : WithTop ℤ) ∧
  (term f k).coeff ≠ 0 ∧
  Tendsto (fun z => exterior f z / (z-k)^(term f k).order)
    (𝓝[≠] k) (𝓝 (term f k).coeff) ∧
  ∀ n : ℕ, ExteriorClearing.sufficient f k < n →
    Laurent.coeff (root f k) 0 (U k (root f k) n) =
      ExteriorClearing.value f n k / unit (n+1) k (root f k) (root f k)

def Transform (R : ℝ) (k : ℂ) : Prop :=
  Meromorphic (ExteriorRaw.raw R k) ∧
  (∀ w : ℂ, threshold k+1 < w.re → Raw R k w (ExteriorRaw.raw R k w)) ∧
  (∀ G : ℂ → ℂ, ∀ b : ℝ, Meromorphic G → (∀ w : ℂ, b < w.re → Raw R k w (G w)) →
    ∀ p : ℂ, G =ᶠ[𝓝[≠] p] ExteriorRaw.raw R k) ∧
  ∀ p : ℂ, ((-3:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (ExteriorRaw.raw R k) p ∧
    (0 < p.re → ((-2:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (ExteriorRaw.raw R k) p) ∧
    ∀ n : ℕ, p ∈ window k n →
      Regular p (fun w => ExteriorRaw.raw R k w -
        ∑ j ∈ Finset.range (mult (n+1) k p),
          Laurent.coeff p j (U k p n) / (w-p)^(mult (n+1) k p - j)) ∧
      (Regular p (ExteriorRaw.raw R k) ↔
        ∀ j < mult (n+1) k p, Laurent.coeff p j (U k p n) = 0)

variable {R : ℝ} {k : ℂ}

theorem separated (hr : 0 < R) (hk : Cone.Nonresonant k) (f : Face) :
    HasResidue (ExteriorRaw.raw R k) (root f k) (exterior f k) ∧ exterior f k ≠ 0 := by
  have he := interval hr (generic hk f)
  rw [convert_formula hk] at he
  exact ⟨he,CompleteAbsolute.nonzero hk f⟩

theorem formulas (hr : 0 < R) (hk : Cone.Nonresonant k) :
    HasResidue (ExteriorRaw.raw R k) (Cone.w₄ k) (Mellin.firstExterior k) ∧
    HasResidue (ExteriorRaw.raw R k) (Cone.w₃ k) (AbsoluteSecond.secondExterior k) ∧
    HasResidue (ExteriorRaw.raw R k) (Cone.w₂ k) (thirdExterior k) ∧
    Mellin.firstExterior k ≠ 0 ∧ AbsoluteSecond.secondExterior k ≠ 0 ∧ thirdExterior k ≠ 0 :=
  ⟨(separated hr hk .triple).1,(separated hr hk .radial).1,(separated hr hk .pair).1,
    (separated hr hk .triple).2,(separated hr hk .radial).2,(separated hr hk .pair).2⟩

theorem branch (hr : 0 < R) (k : ℂ) (f : Face) : Branch R k f := by
  obtain ⟨hm,_,hs,ho,hn,hl⟩ := AbsolutePhysical.continuation f k
  exact ⟨fun h => ⟨interval hr h,regular hr h,limit h⟩,
    (ExteriorContinuation.nearby k).mono fun _ h => (separated hr h f).1,
    hm,hs,ho,hn,hl,fun _ h => ExteriorPoles.first h⟩

theorem transform (hr : 0 < R) (k : ℂ) : Transform R k := by
  obtain ⟨hm,ha,hu⟩ := ExteriorRaw.continuation hr k
  refine ⟨hm,ha,hu,fun p => ?_⟩
  obtain ⟨h₁,h₂⟩ := ExteriorMaximum.order hr k p
  exact ⟨h₁,h₂,fun _ hp => ⟨principal hr hp,removable hr hp⟩⟩

theorem all_three (k : ℂ) (R : ℝ) (hr : 0 < R) :
    Transform R k ∧ Branch R k .triple ∧ Branch R k .radial ∧ Branch R k .pair :=
  ⟨transform hr k,branch hr k _,branch hr k _,branch hr k _⟩

/-- The unit interval form has no auxiliary hypotheses. -/
theorem unit_interval (k : ℂ) :
    Transform 1 k ∧ Branch 1 k .triple ∧ Branch 1 k .radial ∧ Branch 1 k .pair :=
  all_three k 1 zero_lt_one

end Cue.ExteriorCertificate
