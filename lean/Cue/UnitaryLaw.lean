import Cue.UnitaryIBP

/-! # The joint moment recursion for Haar U(3) -/
noncomputable section
namespace Cue.UnitaryLaw
open MeasureTheory UnitaryBase UnitaryRotation UnitaryContractions WeylZero WeylWords WeylModel
open UnitaryRotation.Plane UnitaryRotation.Axis

theorem zero (p q a b : ℕ) : mean data (residual 16 p q a b) = 0 := by
  let f := fun (v : Plane) (r : Axis) => UnitaryIBP.term v r p q a b
  have h (v : Plane) (r : Axis) : ZeroMean μ (f v r) := UnitaryIBP.zero v r p q a b
  have hb (v : Plane) : ZeroMean μ (fun A => blockSum (fun v r => f v r A) v) :=
    (((h v phase).times 2).add ((h v skew).times 3)).add ((h v imag).times 3)
  have ht : ZeroMean μ (fun A => total (fun v r => f v r A)) :=
    ((hb p01).add (hb p02)).add (hb p12)
  have he : ∀ A, total (fun v r => f v r A) = residual 16 p q a b (tr A) (dt A) :=
    fun A => combine A _ _ _
  exact (ht.replace he).zero

theorem relations : Relations (table data) :=
  ⟨WeylModel.star data,centre data mass UnitaryPhase.central,loop data zero⟩

end Cue.UnitaryLaw
