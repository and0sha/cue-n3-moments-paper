import Cue.Certificates
import Cue.SharpData

/-!
Additional file, ascending-shift and flat-period certificates. These are
not imported by Cue.Theorem31.
-/
namespace Cue.Certificates
open Cue.Input Cue.Period Cue.Poly

/-- All eight data files parsed successfully. -/
theorem inputs : parsed = true := by native_decide

/-- Section 4.4, denominator-cleared physical period shift k ↦ k+1. -/
theorem shift_up : (shiftLHS upF true).denote = shiftUpRHS.denote :=
  certify_sound (n := 11409) (by native_decide)

/-- Section 5.3, polynomial identity underlying the flat period (5.6). -/
theorem flat56 : (flatLHS flatF).denote = flatRHS.denote :=
  certify_sound (n := 281) (by native_decide)

end Cue.Certificates

namespace Cue.SharpData

theorem valid : Input.ok parse = true := by native_decide

end Cue.SharpData
