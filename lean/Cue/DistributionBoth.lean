import Cue.DistributionUnique
import Cue.InversionMeasure

/-! # The same meromorphic equation in ds and du on the full axis -/
noncomputable section
namespace Cue.DistributionBoth
open TopologicalSpace Filter Set Metric MeasureTheory DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis DistributionEquation
  DistributionUnique InversionWeight InversionAnalytic InversionDual InversionMeasure
open scoped Topology Distributions

variable {a : ℂ}

theorem same (a : ℂ) : Regular N a ↔ Regular M a := InversionLaurent.admits_iff _ _

theorem both (ha : Regular M a) :
    (∀ φ : Test, value N a φ = value M a (T (-L) 2 a φ)) ∧
    (Solves a (value M a) ↔ SolvesU a (value N a)) ∧
    Solves a (value M a) ∧ SolvesU a (value N a) := by
  have he := InversionLaurent.eval (-L) 2 ha
  have hi := equivalence a (value M a) (value N a) he
  have hs := DistributionEquation.regular ha
  exact ⟨he,hi,hs,hi.mp hs⟩

theorem around (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Regular M z ∧ Regular N z ∧
      Solves z (value M z) ∧ SolvesU z (value N z) := by
  filter_upwards [DistributionEquation.around a] with z hz using
    ⟨hz.1,(same z).mpr hz.1,(both hz.1).2.2⟩

theorem weak :
    Weak (family M) ∧ Weak (family N) :=
  ⟨DistributionUnique.weak existsOrder,DistributionUnique.weak
    (fun z => ⟨4,InversionLaurent.transform_admits (DistributionPoles.four z) _ _⟩)⟩

theorem holomorphic (ha : Regular M a) :
    HolomorphicAt (family M) a ∧ HolomorphicAt (family N) a :=
  ⟨DistributionUnique.holomorphic ha,DistributionUnique.holomorphic ((same a).mpr ha)⟩

/-- Multiplication by the same minimal power produces nonzero leading
distributions in both coordinates at every pole. At a regular point
the power is zero and these are the ordinary values. -/
theorem global (a : ℂ) :
    ∃ (m : ℕ) (A B : D), Minimal M a m ∧ Minimal N a m ∧ m ≤ 4 ∧
      (m ≠ 0 → SharpPoles.Candidate a ∧ ∃ q : ℚ, q ≤ -1 ∧ a = (q:ℂ)) ∧
      Laurent M a m A ∧ Laurent N a m B ∧
      (∀ φ : Test, B φ = A (T (-L) 2 a φ)) ∧
      (Solves a A ↔ SolvesU a B) ∧ Solves a A ∧ SolvesU a B := by
  obtain ⟨m,H,r,hm,hb,hp,h,hn⟩ := DistributionPoles.exactOrder a
  have hu := InversionLaurent.transform_chart h (-L) 2
  let A := h.disk.atPoint h.disk.center
  let B := hu.disk.atPoint hu.disk.center
  have he : ∀ φ : Test, B φ = A (T (-L) 2 a φ) := fun _ => rfl
  have hi := equivalence a A B he
  have hs := DistributionEquation.leading h
  exact ⟨m,A,B,hm,InversionLaurent.order _ _ hm,hb,hp,laurent h hn,
    laurent hu (InversionLaurent.nonzero _ _ hn),he,hi,hs,hi.mp hs⟩

theorem unique {Y : ℂ → 𝓓'(axis, ℂ)} (h : Weak Y)
    (he : ∀ z : ℂ, 3 < z.re → ∀ φ : 𝓓(axis, ℝ),
      Y z φ = ∫ s in Ioi 0, MatrixWeyl.moment z s * (φ s : ℂ)) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Y z = family M z := by
  refine DistributionUnique.unique h weak.1 (fun z hz => ?_) a
  ext φ
  exact (he z hz φ).trans (integral_s (by linarith : -1 < z.re) (complexify φ)).2.symm

theorem unique_u {Y : ℂ → 𝓓'(axis, ℂ)} (h : Weak Y)
    (he : ∀ z : ℂ, 3 < z.re → ∀ φ : 𝓓(axis, ℝ),
      Y z φ = ∫ u in Ioi 0, F z u * (φ u : ℂ)) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Y z = family N z := by
  refine DistributionUnique.unique h weak.2 (fun z hz => ?_) a
  ext φ
  exact (he z hz φ).trans (integral_u (by linarith : -1 < z.re) (complexify φ)).2.symm

end Cue.DistributionBoth
