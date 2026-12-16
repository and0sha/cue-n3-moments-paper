import Cue.CrossSum
import Cue.CrossStrip

/-! # The radial discrepancy has a regular germ throughout the basic strip
Its extension vanishes at zero by the cancellation at the odd ordinary
Mellin point and the independent exterior estimate. -/
noncomputable section
namespace Cue.CrossRadial
open Complex Filter Cone EdgeFactors EdgeResidue PrincipalPart
open scoped Topology Real

variable {k : ℂ}

theorem regular (hp : CrossHalf.Pair) (hk : -1 < k.re) (hk' : k.re ≤ 0) :
    Regular k (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) :=
  CrossStrip.regular hp hk hk'

theorem defect_zero (hr : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] 0,
    amplitude false .radial z = (z-(0:ℂ))^2*H z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
    (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) =ᶠ[𝓝[≠] 0] F := by
  have hk : -1 < (0:ℂ).re := by norm_num
  have hc : CrossRows.Clean 0 := by simpa using CrossNatPole.clean 0
  have hp : w₃ 0 = -↑(5:ℕ) := by norm_num [w₃]
  obtain ⟨R,hR,hu,hd⟩ := CrossRows.around hk hc hp
  obtain ⟨G,hG,h₀,he⟩ := CrossSum.extends_zero (f := .radial) hp (by decide)
    (by norm_num) hR hu hd
  obtain ⟨H,hH,he'⟩ := hr
  refine ⟨fun z => G z - (1 + 2*cos (π*z))*((z-0)^2*H z),
    hG.sub ((analyticAt_const.add (analyticAt_const.mul (CrossPair.analytic_T 0))).mul
      (((analyticAt_id.sub analyticAt_const).pow _).mul hH)),by simp [h₀],?_⟩
  filter_upwards [he,he'] with z hz hz'
  rw [← hz,hz']
  ring

end Cue.CrossRadial
