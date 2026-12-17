import Cue.ExteriorSimple

/-! # A nonzero removable value at k = -1 -/
noncomputable section
namespace Cue.ExteriorRemovable
open Complex Filter AbsoluteForm AbsoluteValues AbsoluteSpecial AbsoluteGamma
open ExteriorReciprocal ExteriorLaurent ExteriorOrders
open scoped Real Topology

theorem ordinary (a : ℂ) {s : ℂ} (h : g s ≠ 0) : atom a s = unit (g s) := by
  unfold atom
  split
  · rename_i he
    apply False.elim
    exact h (by rw [g,(Gamma_eq_zero_iff _).mpr he,inv_zero])
  · rfl

theorem negative : g (-3/2) = 3/(4*S) := by
  rw [AbsoluteForm.next (-3/2),show (-3/2:ℂ)+1 = -1/2 by norm_num,
    AbsoluteForm.next (-1/2),show (-1/2:ℂ)+1 = 1/2 by norm_num,g12]
  ring

theorem radial : term .radial (-1) = ⟨0,U/(6*π)⟩ := by
  have h₁ := ordinary (-1) (g_pos (x := 1) (by norm_num))
  have h₃ := ordinary 1 (g_pos (x := 3) (by norm_num))
  have h : g (-3/2) ≠ 0 := by rw [negative];exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) sn)
  have h₀ := at_zero (-1) 0
  have h₂ := at_zero (-3) 2
  norm_num at h₀ h₂
  simp only [term,top,bottom,prefactor,AbsolutePositive.base]
  rw [neg_neg,sub_self,show (1:ℂ)-5/2 = -3/2 by norm_num,
    show -3*(-1:ℂ)-5 = -2 by norm_num,show (-1:ℂ)+4 = 3 by norm_num,
    h₀,h₁,h₂,h₃,ordinary (-1) h,g1,g3,negative,cpow_neg,cpow_one]
  norm_num [ExteriorLaurent.Term.div,ExteriorLaurent.Term.sq,ExteriorLaurent.Term.mul,
    unit,zeroTerm,Nat.factorial,c₃]
  have hs := sn
  have hp := pn
  field_simp
  rw [sqS]
  ring

theorem limit : Tendsto AbsoluteSecond.secondExterior (𝓝[≠] (-1)) (𝓝 (U/(6*π))) := by
  have h := ExteriorLimits.finite .radial (-1) (by rw [radial])
  simpa only [ExteriorLimits.value,radial,if_true,CompleteAbsolute.exterior] using h

end Cue.ExteriorRemovable
