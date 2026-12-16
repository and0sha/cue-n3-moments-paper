import Cue.ZeroLocus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differentiation on the moving torus

Use logarithmic radius parameter `t = log u`. Joint smoothness gives a
uniform bound on each compact parameter interval times the angular cube.
Thus the derivative of the *pulled-back* integral is the integral of
the total derivative. This step includes the motion of the cycle.
Replacing the total derivative with a fixed-root derivative also requires
cancellation of the angular terms by periodicity.
-/

noncomputable section
namespace Cue.Torus

open ZeroLocus MeasureTheory Set Filter
open scoped Topology Real

/-- Closed angular cube. Opposite faces have zero volume. -/
def cube : Set Angles := Icc (0 : Angles) (2 * π, 2 * π, 2 * π)

theorem cube_compact : IsCompact cube := isCompact_Icc

/-- Integrate without the constant prefactor from the Weyl formula. -/
def integrate (F : Point → ℂ) (t : ℝ) := ∫ a in cube, F (t, a)

/-- Total derivative with respect to `log u` after the parametrization. -/
def dt (F : Point → ℂ) (p : Point) := fderiv ℝ F p ((1, 0) : Point)

variable {S : Set Angles} {F : Point → ℂ} {n : ℕ}

theorem dt_contDiff (hF : ContDiff ℝ (↑n + 1) F) :
    ContDiff ℝ n (dt F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const

theorem dt_deriv (hF : ContDiff ℝ 1 F) (t : ℝ) (a : Angles) :
    HasDerivAt (fun x => F (x, a)) (dt F (t, a)) t := by
  have h : HasDerivAt (fun x : ℝ => (x, a)) ((1, 0) : Point) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t a)
  exact (hF.differentiable_one (t, a)).hasFDerivAt.comp_hasDerivAt t h

theorem angular_integrable (hS : IsCompact S) (hF : Continuous F) (t : ℝ) :
    IntegrableOn (fun a => F (t, a)) S :=
  ContinuousOn.integrableOn_compact hS
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn

private theorem local_bound (hS : IsCompact S) (hF : Continuous F) (t : ℝ) :
    ∃ C : ℝ, ∀ᵐ a ∂volume.restrict S, ∀ x ∈ Icc (t-1) (t+1), ‖F (x, a)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod hS).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem hS.measurableSet] with a ha x hx
  exact hC (x, a) ⟨hx, ha⟩

theorem continuous_integral (hS : IsCompact S) (hF : Continuous F) :
    Continuous (fun t => ∫ a in S, F (t, a)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C, hC⟩ := local_bound hS hF t
  apply continuousAt_of_dominated (F := fun x a => F (x, a))
    (bound := fun _ => C)
  · exact Eventually.of_forall fun x => (angular_integrable hS hF x).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with x hx
    exact hC.mono fun a ha => ha x hx
  · exact integrableOn_const hS.measure_lt_top.ne
  · exact Eventually.of_forall fun a =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem hasDerivAt_integral (hS : IsCompact S) (hF : ContDiff ℝ 1 F) (t : ℝ) :
    HasDerivAt (fun x => ∫ a in S, F (x, a)) (∫ a in S, dt F (t, a)) t := by
  have hd : Continuous (dt F) := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := local_bound hS hd t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x a => F (x, a)) (F' := fun x a => dt F (x, a)) (bound := fun _ => C)
    (Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith))
    (Eventually.of_forall fun x => (angular_integrable hS hF.continuous x).aestronglyMeasurable)
    (angular_integrable hS hF.continuous t) (angular_integrable hS hd t).aestronglyMeasurable
    hC (integrableOn_const hS.measure_lt_top.ne)
    (Eventually.of_forall fun a x _ => dt_deriv hF x a)).2

theorem contDiff_integral (hS : IsCompact S) (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun t => ∫ a in S, F (t, a)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_integral hS hF.continuous
  | succ n ih =>
    rw [Nat.cast_succ] at hF ⊢
    have h1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have h := hasDerivAt_integral hS h1
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (h t).differentiableAt, by simp, ?_⟩
    rw [funext (fun t => (h t).deriv)]
    exact ih (dt_contDiff hF)

theorem iteratedDeriv_integral (hS : IsCompact S) (hF : ContDiff ℝ n F) :
    iteratedDeriv n (fun t => ∫ a in S, F (t, a)) =
      (fun t => ∫ a in S, (dt^[n] F) (t, a)) := by
  induction n generalizing F with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ] at hF
    have h1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have h := hasDerivAt_integral hS h1
    rw [iteratedDeriv_succ', funext (fun t => (h t).deriv), ih (dt_contDiff hF),
      Function.iterate_succ_apply]

variable {k : ℂ} {j : ℕ}

theorem jet_integral_contDiff (hk : 3 < k.re) (hj : j ≤ 6) (q : Ring6) :
    ContDiff ℝ (↑(6-j : ℕ)) (integrate (jet k j q)) :=
  contDiff_integral cube_compact (jet_contDiff hk hj q)

theorem jet_integral_derivative (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6) (t : ℝ) :
    HasDerivAt (integrate (jet k j q)) (integrate (dt (jet k j q)) t) t := by
  apply hasDerivAt_integral cube_compact
  apply (jet_contDiff hk (show j ≤ 6 by omega) q).of_le
  exact_mod_cast (show 1 ≤ 6 - j by omega)

theorem weight_integral_contDiff (hk : 3 < k.re) :
    ContDiff ℝ 6 (integrate (weight k)) := by
  simpa only [Nat.cast_ofNat] using contDiff_integral (n := 6) cube_compact
    (F := weight k) (by simpa only [Nat.cast_ofNat] using weight_contDiff hk)

theorem weight_integral_iteratedDeriv (hk : 3 < k.re) (hj : j ≤ 6) :
    iteratedDeriv j (integrate (weight k)) = integrate (dt^[j] (weight k)) := by
  apply iteratedDeriv_integral cube_compact
  exact (weight_contDiff hk).of_le (by exact_mod_cast hj)

end Cue.Torus
