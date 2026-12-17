import Cue.UnitaryRotation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The central determinant moments under Haar probability -/
noncomputable section
namespace Cue.UnitaryPhase
open Complex Matrix UnitaryBase UnitaryRotation WeylModel WeylWords MeasureTheory
open scoped Matrix ComplexConjugate

@[simp] theorem C₀ : C 0 = 1 := by simp [C]
@[simp] theorem S₀ : S 0 = 0 := by simp [S]
@[fun_prop] theorem cont_C : Continuous C := continuous_ofReal.comp Real.continuous_cos
@[fun_prop] theorem cont_S : Continuous S := continuous_ofReal.comp Real.continuous_sin

theorem dC (t : ℝ) : HasDerivAt C (-S t) t := by
  simpa only [C,S,ofReal_neg] using (Real.hasDerivAt_cos t).ofReal_comp

theorem dS (t : ℝ) : HasDerivAt S (C t) t := (Real.hasDerivAt_sin t).ofReal_comp

theorem star_deriv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => conj (f s)) (conj v) t :=
  (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h

def phase (t : ℝ) := C t + I*S t

theorem unit (t : ℝ) : phase t * conj (phase t) = 1 := by
  simpa [UnitaryRotation.fst,UnitaryRotation.snd,phase] using circle Axis.phase t

def scale (t : ℝ) : U := by
  refine ⟨!![phase t,0,0;0,1,0;0,0,1],?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,
      ← starRingEnd_apply,unit]

theorem determinant (t : ℝ) : dt (scale t) = phase t := by
  simp [dt,scale,Matrix.det_fin_three]

theorem central (a b : ℕ) (h : a ≠ b) : table data 0 0 a b = 0 := by
  let X := table data 0 0 a b
  have he : (fun t => phase t ^ a * conj (phase t) ^ b * X) = fun _ => X := by
    funext t
    change _ * (∫ A : U, word 0 0 a b (tr A) (dt A) ∂μ) =
      ∫ A : U, word 0 0 a b (tr A) (dt A) ∂μ
    rw [← integral_const_mul,← translate (scale t) (fun A => word 0 0 a b (tr A) (dt A))]
    apply integral_congr_ae
    filter_upwards with A
    simp only [UnitaryBase.mul,determinant,word,pow_zero,map_mul,mul_pow]
    ring
  have hd : HasDerivAt phase I 0 := by
    simpa using (dC 0).add ((dS 0).const_mul I)
  have hh := ((hd.fun_pow a).fun_mul ((star_deriv hd).fun_pow b)).mul_const X
  rw [he] at hh
  have ht := hh.unique (hasDerivAt_const (0:ℝ) X)
  have hp : phase 0 = 1 := by simp [phase]
  have hu : ((a:ℂ)-b)*I*X = 0 := by
    simp only [hp,one_pow,map_one,conj_I,mul_one,one_mul] at ht
    linear_combination ht
  exact (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (sub_ne_zero.mpr
    (by exact_mod_cast h)) I_ne_zero)

end Cue.UnitaryPhase
