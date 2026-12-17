import Cue.InversionAnalytic

/-! # Transport of the minimal Laurent order

The inverse transformation has the opposite constant in the exponential
and the same Jacobian exponent. Consequently each direction preserves
the full set of admissible orders. -/
noncomputable section
namespace Cue.InversionLaurent
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis InversionWeight InversionAnalytic
open scoped Topology ContDiff Distributions

variable {F H : Family axis} {a : ℂ} {r : ℝ} {m : ℕ}

theorem transform_chart (h : Chart F a m H r) (c e : ℂ) :
    Chart (transform c e F) a m (transform c e H) (r/2) := by
  refine ⟨InversionAnalytic.disk h.disk c e,?_⟩
  filter_upwards [h.clears] with z hz φ using hz (T c e z φ)

theorem transform_admits (h : Admits F a m) (c e : ℂ) : Admits (transform c e F) a m := by
  obtain ⟨H,r,hh⟩ := h
  exact ⟨_,_,transform_chart hh c e⟩

theorem involution (F : Family axis) (c e : ℂ) : transform c e (transform (-c) e F) = F := by
  funext φ z
  simp only [transform,inverse]

theorem admits_iff (c e : ℂ) : Admits (transform c e F) a m ↔ Admits F a m := by
  refine ⟨fun h => ?_,fun h => transform_admits h c e⟩
  simpa only [show transform (-c) e (transform c e F) = F by
    simpa only [neg_neg] using involution F (-c) e] using transform_admits h (-c) e

theorem order (c e : ℂ) (h : Minimal F a m) : Minimal (transform c e F) a m :=
  ⟨transform_admits h.1 c e,fun j hj => h.2 j ((admits_iff c e).mp hj)⟩

theorem eval (c e : ℂ) (ha : Regular F a) (φ : Test) :
    value (transform c e F) a φ = value F a (T c e a φ) := by
  obtain ⟨H,r,h⟩ := ha
  rw [DistributionOrder.eval (transform_chart h c e),DistributionOrder.eval h]
  rfl

theorem nonzero (c e : ℂ) (hn : m = 0 ∨ ∃ φ, H φ a ≠ 0) :
    m = 0 ∨ ∃ ψ, transform c e H ψ a ≠ 0 := by
  rcases hn with h|⟨φ,hφ⟩
  · exact .inl h
  obtain ⟨ψ,he⟩ := surj c e a φ
  exact .inr ⟨ψ,by rwa [transform,he]⟩

end Cue.InversionLaurent
