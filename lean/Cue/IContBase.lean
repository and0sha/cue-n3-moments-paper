import Cue.InnerCutoff
import Cue.Haar

/-! # Integration of smooth transverse profiles

The cutoff in the Mellin coordinate leaves a compact transverse
interval. Differentiability is only needed along this interval.
-/
noncomputable section
namespace Cue.IContBase

open InnerFactor MeasureTheory Set Filter
open scoped Topology ContDiff

def line := Icc (-4 : ℝ) 4
def profile (F : Z → ℂ) (y : ℝ) := ∫ t in line, F (y,t)
def dy (F : Z → ℂ) (p : Z) := fderiv ℝ F p (1,0)

variable {F : Z → ℂ} {n : ℕ}

def Smooth (F : Z → ℂ) := ∀ p : Z, p.2 ∈ line → ContDiffAt ℝ ∞ F p

theorem dy_smooth (hF : Smooth F) : Smooth (dy F) := by
  intro p hp
  exact ((hF p hp).fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffAt_const

theorem integrable (hF : Smooth F) (x : ℝ) :
    IntegrableOn (fun t => F (x,t)) line := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro t ht
  exact ((hF (x,t) ht).continuousAt.comp
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem bound (hF : Smooth F) (x : ℝ) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict line, ∀ y ∈ Icc (x-1) (x+1), ‖F (y,t)‖ ≤ C := by
  have hc : ContinuousOn F (Icc (x-1) (x+1) ×ˢ line) :=
    fun p hp => (hF p hp.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨C,(ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => hC (y,t) ⟨hy,ht⟩⟩

theorem differentiates (hF : Smooth F) (x : ℝ) :
    HasDerivAt (profile F) (profile (dy F) x) x := by
  obtain ⟨C,hC⟩ := bound (dy_smooth hF) x
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => F (y,t)) (F' := fun y t => dy F (y,t)) (bound := fun _ => C)
    (Icc_mem_nhds (show x-1 < x by linarith) (show x < x+1 by linarith))
    (Eventually.of_forall fun y => (integrable hF y).aestronglyMeasurable)
    (integrable hF x) (integrable (dy_smooth hF) x).aestronglyMeasurable
    hC (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  intro y _
  have hh : HasDerivAt (fun u : ℝ => (u,t)) ((1,0):Z) y :=
    (hasDerivAt_id' y).prodMk (hasDerivAt_const y t)
  exact ((hF (y,t) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hh

theorem smooth_profile (hF : Smooth F) : ContDiff ℝ ∞ (profile F) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (differentiates hF x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (differentiates hF t).differentiableAt,by simp,?_⟩
    rw [funext fun t => (differentiates hF t).deriv]
    exact ih (dy_smooth hF)

def cut (y : ℝ) : ℂ := Real.smoothTransition (2-16*y^2)

theorem smooth_cut : ContDiff ℝ ∞ cut := by
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun y : ℝ => 2-16*y^2) by fun_prop))

theorem at_zero {y : ℝ} (h : |y| ≤ 1/4) : cut y = 1 := by
  rw [cut,Real.smoothTransition.one_of_one_le,Complex.ofReal_one]
  nlinarith [sq_abs y,abs_nonneg y]

theorem at_large {y : ℝ} (h : 1/2 ≤ |y|) : cut y = 0 := by
  rw [cut,Real.smoothTransition.zero_of_nonpos,Complex.ofReal_zero]
  nlinarith [sq_abs y]

def Near (F : Z → ℂ) := ∀ p : Z, |p.1| ≤ 1/2 → p.2 ∈ line → ContDiffAt ℝ ∞ F p

def truncated (F : Z → ℂ) (p : Z) := cut p.1 * F p

theorem smooth_truncated (hF : Near F) : Smooth (truncated F) := by
  intro p hp
  rcases le_or_gt |p.1| (1/2) with h|h
  · exact (smooth_cut.contDiffAt.comp p contDiffAt_fst).mul (hF p h hp)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.abs.continuousAt (x := p)).eventually (lt_mem_nhds h)] with z hz
  rw [truncated,at_large (le_of_lt hz),zero_mul]

end Cue.IContBase
