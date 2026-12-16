import Cue.NoZeroClear
import Cue.NoZeroStart

/-! # Filling all resonances of the normalized exterior functions -/
noncomputable section
namespace Cue.NoZeroStrip
open PrincipalPart EdgeFactors EdgeResidue NoZeroTrig NoZeroClear

theorem clears (f : Face) : ∀ k : ℂ, -1 < k.re →
    Regular k (fun z => T f z * amplitude false f z) := by
  apply NoZeroClear.clear (f := f)
  intro k hl hu
  cases f
  · exact NoZeroTriple.regular (LimitStrip.recurs _ false) hl hu
  · by_cases h : k = 0
    · subst k;exact NoZeroStart.radial
    exact divide hl hu h 3 (NoZeroPole.radial hl hu h)
  · by_cases h : k = 0
    · subst k;exact NoZeroStart.pair
    exact divide hl hu h 2 (NoZeroPole.pair hl hu h)

end Cue.NoZeroStrip
