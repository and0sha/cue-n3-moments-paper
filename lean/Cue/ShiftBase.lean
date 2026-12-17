import Cue.WeakShift
import Cue.Glue

/-!
# Common inputs of the two distributional recurrences

Both elimination identities use the same scalar denominator and the
same initial pairing. They can be checked independently.
-/
namespace Cue.DescentData

def den := -4 * Period.k^2 * (2*Period.k+7)

end Cue.DescentData

noncomputable section
namespace Cue.ShiftIdentity
open TestFamily WeakShift ShiftTests
variable {a c : ℝ}

def constant (k : ℂ) : ℂ := -4 * k^2 * (2*k+7)

def pair (a c : ℝ) (F : ℂ → ℝ → ℂ) (k : ℂ) :=
  ∫ t in a..c, raw k t * F k t

abbrev Tests (a c : ℝ) := {F // Ready a c F}
def initial (f : Tests a c) := pair a c f.val

theorem analytic (hac : a ≤ c) (f : Tests a c) (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (initial f) z := Equation.weak_analytic hac f.property.1.joint f.property.1.parameter hz

end Cue.ShiftIdentity
