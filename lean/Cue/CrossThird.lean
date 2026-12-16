import Cue.CrossNatPole

/-! # Ordinary crossings of the radial root in the basic strip -/
noncomputable section
namespace Cue.CrossThird
open Complex Filter Cone EdgeFactors EdgeResidue PrincipalPart
open scoped Topology Real

variable {k : ℂ} {j : ℕ}

def E (w : ℂ) := 2*cos (π*(-(w+5)/3))

theorem analytic (w : ℂ) : AnalyticAt ℂ E w :=
  (show Differentiable ℂ E by unfold E;fun_prop).analyticAt _

theorem parity (h : j = 3 ∨ j = 4) : E (-↑j) = (-1)^j := by
  have h₁ : cos ((π:ℂ)/3) = 1/2 := by
    have h' := congrArg Complex.ofReal Real.cos_pi_div_three
    push_cast at h'
    exact h'
  unfold E
  rcases h with rfl|rfl
  · rw [show (π:ℂ)*(-(-↑(3:ℕ)+5)/3) = -((π:ℂ) - π/3) by push_cast;ring,
      cos_neg,cos_pi_sub,h₁]
    norm_num
  · rw [show (π:ℂ)*(-(-↑(4:ℕ)+5)/3) = -((π:ℂ)/3) by push_cast;ring,
      cos_neg,h₁]
    norm_num

theorem third (hk : -1 < k.re) (hc : CrossRows.Clean k) (hp : w₃ k = -↑j)
    (hj : j = 3 ∨ j = 4) :
    Regular k (fun z => amplitude true .radial z - (2*cos (π*z))*amplitude false .radial z) := by
  obtain ⟨R,hr,hu,hd⟩ := CrossRows.around hk hc hp
  have h := CrossMoving.remove (f := .radial) hk hp (analytic _) (parity hj) hr hu hd
  have he : ∀ z, -(w₃ z+5)/3 = z := by intro z;unfold w₃;ring
  unfold CrossMoving.defect E at h
  simp only [root,he] at h
  exact h

end Cue.CrossThird
