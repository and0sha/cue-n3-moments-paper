import Cue.CertSmall
import Cue.PackedEuler

/-!
# Full polynomial identities in the six-variable integer ring

In both comparisons the first four coordinates have homogeneous degree
six. The kernel checks the degree and coefficient bounds as well as the
integer equalities. Projection to the original expressions is by rfl.
-/
namespace Cue.Certificates
open Cue.Input Cue.Period Cue.Poly Cue.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def momentRadix : Radix := ⟨72,7,16,26⟩
def shiftRadix : Radix := ⟨60,7,13,20⟩

theorem moment_check : Witness.verify momentRadix (Model.lhs Model.main) Model.shortRhs = true := by
  decide +kernel

/-- The exact polynomial part of Theorem 3.1, with symbolic k and u. -/
theorem moment32 :
    (B * R mainF + (k-5) * X mainF B).denote = (d * Y).denote :=
  Witness.certify _ _ _ rfl rfl moment_check

theorem shift_check : Witness.verify shiftRadix
    (Model.shiftLHS Model.down false) Model.shortDown = true := by
  decide +kernel

/-- Section 4.4, denominator-cleared physical period shift k ↦ k-1. -/
theorem shift_down : (shiftLHS downF false).denote = shiftDownRHS.denote :=
  Witness.certify _ _ _ rfl rfl shift_check

end Cue.Certificates
