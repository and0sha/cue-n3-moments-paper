import Cue.AbsoluteSpecial

/-! # Three evaluations and the four cancelled denominator factors -/
noncomputable section
namespace Cue.AbsoluteValues
open Complex AbsoluteForm AbsoluteSpecial AbsoluteGamma
open scoped Real

def a : ℂ := 35*U/(124416*π)
def b : ℂ := 5*U/(15552*π)
def c : ℂ := U*V/(216*(π:ℂ)^2)

def F₄ (z : ℂ) := g (-2*z-9/2)*g (-z-3)
def F₃ (z : ℂ) := g (-z-5/2)*g (-3*z-5)*g (z+5)
def G₃ (z : ℂ) := g (-z-3/2)*g (-3*z-5)*g (z+4)
def G₂ (z : ℂ) := g (z+7/2)*g (-2*z-5/2)

theorem at_five : P .triple (-5) = a * Q .triple (-5) := by
  have hp := pn
  have hs := sn
  rw [P,Q]
  norm_num [a,c₄,cpow_neg,cpow_ofNat,g5,g32,g112,g1]
  field_simp
  ring

theorem at_four₄ : P .triple (-4) = b * F₄ (-4) := by
  have hp := pn
  have hs := sn
  rw [P]
  norm_num [b,c₄,F₄,cpow_neg,cpow_ofNat,g4,g12,g72,g1]
  field_simp
  ring

theorem g3 : g 3 = 1/2 := by
  have h := Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at h
  norm_num [g,h]

theorem at_four₃ : P .radial (-4) = b * F₃ (-4) := by
  have hp := pn
  have hs := sn
  rw [P]
  norm_num [b,c₃,F₃,cpow_neg,cpow_ofNat,g4,g3,g32,g7,g1]
  field_simp
  rw [sqS]
  ring

theorem at_half₃ : P .radial (-5/2) = c * G₃ (-5/2) := by
  have hp := pn
  have hs := sn
  have hv := vn
  simp only [P,power18]
  norm_num [c,c₃,G₃,g52,g32,g1]
  field_simp
  rw [sqV]
  ring

theorem at_half₂ : P .pair (-5/2) = c * G₂ (-5/2) := by
  have hp := pn
  have hs := sn
  simp only [P,power16,c₂_eq]
  norm_num [c,G₂,g52,g12,g1]
  field_simp
  rw [sqS]
  ring

theorem nz_a : a ≠ 0 := by
  have hp := pn
  have hu := un
  simp [a,hu,hp]

theorem nz_b : b ≠ 0 := by
  have hp := pn
  have hu := un
  simp [b,hu,hp]

theorem nz_c : c ≠ 0 := by
  have hp := pn
  have hu := un
  have hv := vn
  simp [c,hu,hv,hp]

theorem nz_five : Q .triple (-5) ≠ 0 := by
  simp only [Q]
  apply mul_ne_zero <;> apply g_pos <;> norm_num

theorem nz_four : F₄ (-4) ≠ 0 ∧ F₃ (-4) ≠ 0 := by
  unfold F₄ F₃
  refine ⟨mul_ne_zero ?_ ?_,mul_ne_zero (mul_ne_zero ?_ ?_) ?_⟩ <;> apply g_pos <;> norm_num

theorem nz_half : G₃ (-5/2) ≠ 0 ∧ G₂ (-5/2) ≠ 0 := by
  unfold G₃ G₂
  refine ⟨mul_ne_zero (mul_ne_zero ?_ ?_) ?_,mul_ne_zero ?_ ?_⟩ <;> apply g_pos <;> norm_num

end Cue.AbsoluteValues
