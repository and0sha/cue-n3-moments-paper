import Cue.OrdStir
import Cue.WeylAE

/-! # Lifting an analytic identity back to the physical moment -/
noncomputable section
namespace Cue.OrdLift

def Good (b s : ℝ) := ∀ k : ℂ, b < k.re →
    AnalyticAt ℂ (fun z => Physical.original z s) k

def Lift (b s : ℝ) :=
  (∃ G : ℂ → ℂ, (∀ k : ℂ, -1 < k.re → AnalyticAt ℂ G k) ∧
    (∀ k : ℂ, 3 < k.re → G k = OrdBase.q k 6 s * Physical.original k s)) → Good b s

end Cue.OrdLift
