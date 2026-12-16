import Cue.OrdEuler
import Cue.BasisRoots

/-! # Pointwise Cramer coordinates in a sixth order system -/
noncomputable section
namespace Cue.BasisCoordinates
open BasisRoots Matrix OrdEuler

def Solves (a : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (t : ℝ) :=
  ContDiffAt ℝ 6 f t ∧ (∑ j ∈ Finset.range 7, a j t * iteratedDeriv j f t) = 0

def jet (f : ℝ → ℂ) (t : ℝ) (j : Fin 6) := iteratedDeriv j f t

def coord (y : Family) (f : ℝ → ℂ) (i : Fin 6) (t : ℝ) :=
  (wronskian y t).cramer (jet f t) i / (wronskian y t).det

variable {t : ℝ} {y : Family} {f : ℝ → ℂ}

theorem represents (hn : (wronskian y t).det ≠ 0) (f : ℝ → ℂ) {j : ℕ} (hj : j < 6) :
    ∑ i, iteratedDeriv j (y i) t * coord y f i t = iteratedDeriv j f t := by
  have he := congrFun (mulVec_cramer (wronskian y t) (jet f t)) (⟨j,hj⟩ : Fin 6)
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at he
  simp_rw [coord,← mul_div_assoc]
  rw [← Finset.sum_div]
  exact (congrArg (· / (wronskian y t).det) he).trans (mul_div_cancel_left₀ _ hn)

theorem diff_det {M : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) t) :
    DifferentiableAt ℝ (fun x => (M x).det) t := by
  simp_rw [det_apply]
  apply DifferentiableAt.fun_sum
  intro σ _
  have hp (s : Finset (Fin 6)) : DifferentiableAt ℝ (fun x => ∏ i ∈ s, M x (σ i) i) t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (h _ _).mul ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa only [he,one_smul] using (hp Finset.univ)
  · simpa [he] using (hp Finset.univ).neg

theorem coord_diff (hn : (wronskian y t).det ≠ 0) (hf : ContDiffAt ℝ 6 f t)
    (hy : ∀ i, ContDiffAt ℝ 6 (y i) t) (i : Fin 6) :
    DifferentiableAt ℝ (coord y f i) t := by
  have hw (j l : Fin 6) : DifferentiableAt ℝ (fun x => wronskian y x j l) t :=
    deriv_at (hy l) j.isLt
  unfold coord
  simp_rw [cramer_apply]
  refine DifferentiableAt.div (diff_det ?_) (diff_det hw) hn
  intro j l
  simp_rw [updateCol_apply]
  by_cases h : l = i
  · simp_rw [if_pos h]
    exact deriv_at hf j.isLt
  · simp_rw [if_neg h]
    exact hw j l

end Cue.BasisCoordinates
