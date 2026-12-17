import Cue.AbsoluteFix

/-! # Shifting the gamma factors in (4.3) -/
noncomputable section
namespace Cue.AbsoluteRational
open Complex Cone
variable {k : ℂ}

def R (k : ℂ) :=
  (2*k+5)*(2*k+7)/((k+1)^2*(k+2)^2*(k+3)*(k+4))

theorem rational (hk : Nonresonant k) :
    R k * (Gamma (k+5/2)*Gamma (k+3)) =
    4 * (Gamma (k+1)^2*Gamma (k+9/2)/Gamma (k+5)) := by
  have h (n : ℕ) : k+n ≠ 0 := by
    intro e
    apply hk.1 (-4*(n:ℤ))
    push_cast
    linear_combination 4*e
  have a : k+1 ≠ 0 := by simpa using h 1
  have b : k+2 ≠ 0 := by simpa using h 2
  have c : k+3 ≠ 0 := by simpa using h 3
  have d : k+4 ≠ 0 := by simpa using h 4
  have e : k+5/2 ≠ 0 := by
    intro he
    apply hk.1 (-10)
    push_cast
    linear_combination 4*he
  have f : k+7/2 ≠ 0 := by
    intro he
    apply hk.1 (-14)
    push_cast
    linear_combination 4*he
  have g : Gamma (k+1) ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    apply hk.1 (-4*(n:ℤ)-4)
    push_cast
    linear_combination 4*he
  have step (x y : ℂ) (hx : x ≠ 0) (eq : y = x+1) : Gamma y = x*Gamma x := by
    rw [eq,Gamma_add_one _ hx]
  rw [R,step _ (k+5) d (by ring),step _ (k+4) c (by ring),step _ (k+3) b (by ring),
    step _ (k+2) a (by ring),step _ (k+9/2) f (by ring),step _ (k+7/2) e (by ring)]
  field_simp
  ring

end Cue.AbsoluteRational
