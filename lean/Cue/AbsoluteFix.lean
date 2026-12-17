import Cue.AbsoluteCollision

/-! # From one evaluated integral to the three absolute constants -/
noncomputable section
namespace Cue.AbsoluteFix
open EdgeFactors EdgeResidue AbsoluteBridge AbsoluteForm AbsoluteValues FirstTransfer
open Cone hiding D
open AbsoluteCollision

theorem triple : Proportional .triple 1 := by
  obtain ⟨d,hd⟩ := proportional .triple
  have he := cleared hd (show (-5:ℂ) ∈ strip by norm_num [strip])
  rw [N,AbsoluteBridge.D,show root .triple (-5) = 11 by norm_num [root,w₄],
    AbsoluteAnchor.numerator,AbsoluteValues.at_five] at he
  change tailProd .triple 26 (-5) 11 * a * Q .triple (-5) =
    tailProd .triple 26 (-5) 11 * (d*(a*Q .triple (-5))) at he
  have hh : 1 = d := by
    apply mul_right_cancel₀ (mul_ne_zero nz_a nz_five)
    rw [one_mul]
    apply mul_left_cancel₀ (FirstTransfer.nonzero 26)
    rwa [← mul_assoc]
  rw [hh]
  exact hd

theorem radial : Proportional .radial 1 := by
  obtain ⟨d,hd⟩ := proportional .radial
  have eq := (four₄ triple).symm.trans (four₃ hd)
  have hh := mul_right_cancel₀ nz_b (mul_left_cancel₀ AbsoluteMeet.four eq)
  rw [hh]
  exact hd

theorem pair : Proportional .pair 1 := by
  obtain ⟨d,hd⟩ := proportional .pair
  have eq := (half₃ radial).symm.trans (half₂ hd)
  have hh := mul_right_cancel₀ nz_c (mul_left_cancel₀ AbsoluteMeet.halves eq)
  rw [hh]
  exact hd

theorem exterior (f : Face) {k : ℂ} (hk : k ∈ ResidueParameter.domain) :
    amplitude false f k = B f k := by
  have h : Proportional f 1 := by
    cases f
    · exact triple
    · exact radial
    · exact pair
  simpa only [one_mul] using h k hk

end Cue.AbsoluteFix
