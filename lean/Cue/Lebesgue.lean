import Cue.WeakGauge

/-!
# The weak equation with respect to Lebesgue measure ds

The formal transpose of θ = s d/ds is minus the derivative of s
times the test function. That extra derivative of s accounts for the
Jacobian of the logarithmic change of variables.
-/

noncomputable section
namespace Cue.Lebesgue

open Filter Complex ZeroLocus Torus Physical WeakGauge
open scoped ContDiff Topology

/-- Negative of the formal transpose of the Euler derivative. -/
def transposeStep (F : ℝ → ℂ) (s : ℝ) := deriv (fun x : ℝ => (x : ℂ) * F x) s

/-- Formal transpose of the actual s operator, for the measure ds. -/
def transpose (k : ℂ) (φ : ℝ → ℂ) (s : ℝ) :=
  ∑ j ∈ Finset.range 7, (-1:ℂ)^j *
    (transposeStep^[j] (fun x : ℝ => Gauge.q k j x * φ x)) s

def pull (F : ℝ → ℂ) (t : ℝ) := (Real.exp t : ℂ) * F (Real.exp t)

variable {k : ℂ} {F φ : ℝ → ℂ}

private theorem smooth_q (k : ℂ) (j : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ => Gauge.q k j x) := by
  have hp (q : Ring6) :
      ContDiff ℝ ∞ (fun x : ℝ => Period.atPoint (Gauge.coordinates k x) q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
      exact contDiff_const
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a m ha =>
      simp only [map_mul]
      apply ha.mul
      simp only [Period.atPoint, MvPolynomial.eval₂Hom_X', Gauge.coordinates]
      fin_cases m <;> first | exact ofRealCLM.contDiff | exact contDiff_const
  exact hp _

theorem transpose_smooth (k : ℂ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (transpose k φ) := by
  have hit (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (j : ℕ) :
      ContDiff ℝ ∞ (transposeStep^[j] g) := by
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (contDiff_infty_iff_deriv.mp (ofRealCLM.contDiff.mul ih)).2
  exact ContDiff.sum (fun j _ =>
    contDiff_const.mul (hit _ ((smooth_q k j).mul hφ) j))

theorem pull_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (pull F) :=
  (ofRealCLM.contDiff.comp Real.contDiff_exp).mul (hF.comp Real.contDiff_exp)

theorem pull_deriv (hF : ContDiff ℝ ∞ F) : deriv (pull F) = pull (transposeStep F) := by
  funext t
  have hd : Differentiable ℝ (fun x : ℝ => (x : ℂ) * F x) :=
    (contDiff_infty_iff_deriv.mp (ofRealCLM.contDiff.mul hF)).1
  exact ((hd (Real.exp t)).hasDerivAt.scomp t (Real.hasDerivAt_exp t)).deriv.trans
    Complex.real_smul

theorem pull_iterate (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    iteratedDeriv j (pull F) = pull (transposeStep^[j] F) := by
  induction j generalizing F with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ', pull_deriv hF, Function.iterate_succ_apply]
    exact ih (contDiff_infty_iff_deriv.mp (ofRealCLM.contDiff.mul hF)).2

theorem pull_transpose (k : ℂ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    adjointS (pull φ) k t = pull (transpose k φ) t := by
  unfold adjointS
  simp only [pull, transpose, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun y : ℝ => Gauge.q k j (exp y) * ((Real.exp y : ℂ) * φ (Real.exp y))) =
      pull (fun x : ℝ => Gauge.q k j x * φ x) := by
    funext y
    rw [pull, ofReal_exp]
    ring
  rw [he, pull_iterate ((smooth_q k j).mul hφ), pull]
  ring

/-- For positive real part, the original integral is continuous, including
the critical values. The nonpositive extension here uses Real.sqrt. -/
theorem original_continuous (hk : 0 < k.re) : Continuous (original k) := by
  have ha : Continuous (fun p : Point => ((0,p.2) : Point)) :=
    continuous_const.prodMk continuous_snd
  have he₁ := (smooth_e₁ (n := 0)).continuous.comp ha
  have he₂ := (smooth_e₂ (n := 0)).continuous.comp ha
  have hΔ := (smooth_Δ (n := 0)).continuous.comp ha
  have hz : Continuous (fun p : Point => (Real.sqrt p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)
  have hb : Continuous (fun p : Point =>
      ‖deriv (Λ p.2) (Real.sqrt p.1 : ℂ)‖ ^ 2) := by
    simp_rw [deriv_norm, fun a z => (cubic_deriv a z).deriv]
    exact (((continuous_const.mul (hz.pow 2)).sub
      ((continuous_const.mul hz).mul he₁)).add he₂).norm.pow 2
  have hp : Continuous (fun p : Point =>
      ((‖deriv (Λ p.2) (Real.sqrt p.1 : ℂ)‖ ^ 2 : ℝ) : ℂ)^k) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inl hk)).comp hb.continuousAt
  exact continuous_const.mul (continuous_integral cube_compact
    (hp.mul (Complex.continuous_ofReal.comp (hΔ.norm.pow 2))))

private theorem pulled_zero {s : ℝ} (hs : 0 < s) (h : φ =ᶠ[𝓝 s] 0) :
    pull φ =ᶠ[𝓝 (Real.log s)] 0 := by
  have ht : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
    simpa only [Real.exp_log hs] using Real.continuous_exp.tendsto (Real.log s)
  filter_upwards [h.comp_tendsto ht] with t ht
  simp only [pull, show φ (Real.exp t) = 0 from ht, mul_zero, Pi.zero_apply]

/-- Weak equation on any positive interval, with the original angular
integral and the formal transpose taken for ds. -/
theorem weak_ds {l r : ℝ} (hl0 : 0 < l) (hlr : l ≤ r)
    (hφ : ContDiff ℝ ∞ φ) (hl : φ =ᶠ[𝓝 l] 0) (hr : φ =ᶠ[𝓝 r] 0)
    (hk : 0 < k.re) :
    (∫ s in l..r, original k s * transpose k φ s) = 0 := by
  have hr0 := lt_of_lt_of_le hl0 hlr
  have h := weak_s (Real.log_le_log hl0 hlr) (pull_smooth hφ)
    (pulled_zero hl0 hl) (pulled_zero hr0 hr) hk
  have hs := intervalIntegral.integral_comp_smul_deriv
    (a := Real.log l) (b := Real.log r) (fun t _ => Real.hasDerivAt_exp t)
    Real.continuous_exp.continuousOn ((original_continuous hk).mul (transpose_smooth k hφ).continuous)
  rw [Real.exp_log hl0, Real.exp_log hr0] at hs
  change (∫ s in l..r, (original k * transpose k φ) s) = 0
  rw [← hs]
  refine (intervalIntegral.integral_congr ?_).trans h
  intro t _
  change Real.exp t • (original k (Real.exp t) * transpose k φ (Real.exp t)) =
    original k (Real.exp t) * adjointS (pull φ) k t
  rw [pull_transpose k hφ, pull, Complex.real_smul]
  ring

end Cue.Lebesgue
