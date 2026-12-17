import Cue.FirstAsymptotic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Separating the arithmetic mean from the trace-free plane -/
noncomputable section
namespace Cue.AbsoluteLinear
open ZeroLocus MeasureTheory Real Set
attribute [local instance] FirstLimit.haar

def coords : Angles ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun v := (v 0,v 1,v 2)
  left_inv _ := rfl
  right_inv v := by ext i;fin_cases i <;> rfl
  map_add' _ _ := by ext i;fin_cases i <;> rfl
  map_smul' _ _ := by ext i;fin_cases i <;> rfl

def T : Angles →ₗ[ℝ] Angles where
  toFun p := (p.1+2*p.2.1,p.1-p.2.1+√3*p.2.2,p.1-p.2.1-√3*p.2.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

theorem det : LinearMap.det T = 6*√3 := by
  rw [← LinearMap.det_conj T coords,← LinearMap.det_toMatrix',Matrix.det_fin_three]
  norm_num [LinearMap.toMatrix'_apply,coords,T,Pi.single_apply,Matrix.cons_val,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide]
  rw [show ![(2:ℝ), -1, -1] (2:Fin 3) = -1 from rfl,
    show ![(1:ℝ), 1, 1] (2:Fin 3) = 1 from rfl,
    show ![(0:ℝ), √3, -√3] (2:Fin 3) = -√3 from rfl]
  ring

theorem change (f : Angles → ℂ) :
    (∫ p, f p) = ((6*√3 : ℝ) : ℂ) * ∫ p, f (T p) := by
  have hn : LinearMap.det T ≠ 0 := by rw [det];positivity
  have hi : Function.Bijective T := (T.equivOfDetNeZero hn).bijective
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := T) (f' := fun _ => LinearMap.toContinuousLinearMap T)
    (fun _ _ => (LinearMap.toContinuousLinearMap T).hasFDerivAt.hasFDerivWithinAt)
    hi.1.injOn f
  have hd : (LinearMap.toContinuousLinearMap T).det = 6*√3 := det
  simpa only [image_univ,hi.2.range_eq,setIntegral_univ,hd,
    abs_of_pos (by positivity : (0:ℝ) < 6*√3),Complex.real_smul,integral_const_mul] using he

end Cue.AbsoluteLinear
