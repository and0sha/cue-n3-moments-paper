import Cue.SeriesLadder

/-! The scalar factors in the three k-recurrences. -/
noncomputable section
namespace Cue.StepRate
open EdgeFactors ResiduePhysical

def den (f : Face) (k : ℂ) := match f with
  | .pair => 32*k^2*(2*k+3)
  | .radial => 12*k^2*(k+3)
  | .triple => 9*k^2*(2*k+7)

def num (i : Bool) (f : Face) (k : ℂ) := match f with
  | .pair => (k+2)*(4*k+3)*(4*k+5)
  | .radial => (-sign i:ℂ)*(2*k+5)*(3*k+4)*(3*k+5)
  | .triple => 2*(k+4)*(4*k+7)*(4*k+9)

end Cue.StepRate
