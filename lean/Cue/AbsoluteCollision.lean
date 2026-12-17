import Cue.AbsoluteMeet
import Cue.AbsoluteValues

/-! # The two common integral values at k = -4 and k = -5/2 -/
noncomputable section
namespace Cue.AbsoluteCollision
open Filter EdgeFactors EdgeResidue AbsoluteBridge AbsoluteForm AbsoluteValues FirstTransfer
open Cone hiding D
open AbsoluteMeet

@[local fun_prop] theorem cont : Continuous g := AbsoluteForm.entire.continuous
variable {d : ℂ}

theorem finish {A B C F L : ℂ} (h : A * F = B * (d*C)) (he : C = L*F) (hn : F ≠ 0) :
    A = B*(d*L) := by
  apply mul_right_cancel₀ hn
  rw [h,he,mul_assoc,mul_assoc]

theorem four₄ (h : Proportional .triple d) :
    numerator false 26 (-4) (7) = residual (w₂ (-4)) (-4) (7) * (d*b) := by
  have hs := AbsoluteMeet.remove (X := w₂) (Y := w₃) (F := F₄) h
    (show (-4:ℂ) ∈ strip by norm_num [strip]) (by unfold w₂;fun_prop)
    (Or.inl ⟨rfl,rfl⟩) (by unfold F₄;fun_prop)
    (fun z => by
      simp only [Q,F₄,root]
      rw [AbsoluteForm.next (-z-4),show (-z-4:ℂ)+1 = -z-3 by ring,
        show w₄ z - w₃ z = -z-4 by unfold w₄ w₃;ring]
      ring)
    (fun z e => by simp only [root,w₄,w₃] at e;linear_combination -e)
  have he := finish hs at_four₄ nz_four.1
  rw [N,show root .triple (-4) = 7 by norm_num [root,w₄]] at he
  exact he

theorem four₃ (h : Proportional .radial d) :
    numerator false 26 (-4) (7) = residual (w₂ (-4)) (-4) (7) * (d*b) := by
  have hs := AbsoluteMeet.remove (X := w₂) (Y := w₄) (F := F₃) h
    (show (-4:ℂ) ∈ strip by norm_num [strip]) (by unfold w₂;fun_prop)
    (Or.inr ⟨rfl,rfl⟩) (by unfold F₃;fun_prop)
    (fun z => by
      simp only [Q,F₃,root]
      rw [AbsoluteForm.next (z+4),show (z+4:ℂ)+1 = z+5 by ring,
        show w₃ z - w₄ z = z+4 by unfold w₃ w₄;ring]
      ring)
    (fun z e => by simp only [root,w₃,w₄] at e;linear_combination e)
  have he := finish hs at_four₃ nz_four.2
  rw [N,show root .radial (-4) = 7 by norm_num [root,w₃]] at he
  exact he

theorem half₃ (h : Proportional .radial d) :
    numerator false 26 (-5/2) (5/2) = residual (w₄ (-5/2)) (-5/2) (5/2) * (d*c) := by
  have hs := AbsoluteMeet.remove (X := w₄) (Y := w₂) (F := G₃) h
    (show (-5/2:ℂ) ∈ strip by norm_num [strip]) (by unfold w₄;fun_prop)
    (Or.inl ⟨rfl,rfl⟩) (by unfold G₃;fun_prop)
    (fun z => by
      simp only [Q,G₃,root]
      rw [AbsoluteForm.next (-z-5/2),show (-z-5/2:ℂ)+1 = -z-3/2 by ring,
        show w₃ z - w₂ z = -z-5/2 by unfold w₃ w₂;ring]
      ring)
    (fun z e => by simp only [root,w₃,w₂] at e;linear_combination -e)
  have he := finish hs at_half₃ nz_half.1
  rw [N,show root .radial (-5/2) = 5/2 by norm_num [root,w₃]] at he
  exact he

theorem half₂ (h : Proportional .pair d) :
    numerator false 26 (-5/2) (5/2) = residual (w₄ (-5/2)) (-5/2) (5/2) * (d*c) := by
  have hs := AbsoluteMeet.remove (X := w₄) (Y := w₃) (F := G₂) h
    (show (-5/2:ℂ) ∈ strip by norm_num [strip]) (by unfold w₄;fun_prop)
    (Or.inr ⟨rfl,rfl⟩) (by unfold G₂;fun_prop)
    (fun z => by
      simp only [Q,G₂,root]
      rw [AbsoluteForm.next (z+5/2),show (z+5/2:ℂ)+1 = z+7/2 by ring,
        show w₂ z - w₃ z = z+5/2 by unfold w₂ w₃;ring]
      ring)
    (fun z e => by simp only [root,w₂,w₃] at e;linear_combination e)
  have he := finish hs at_half₂ nz_half.2
  rw [N,show root .pair (-5/2) = 5/2 by norm_num [root,w₂]] at he
  exact he

end Cue.AbsoluteCollision
