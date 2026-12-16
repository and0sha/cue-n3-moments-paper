import Cue.PairWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Removing the square root in the pair chart

The local variables b, z, Q = 3t²/2 are independent. Power series in
t² give smooth extensions through Q = 0, with no choice of a branch
for t as a function of Q.
-/

noncomputable section
namespace Cue.PairSmooth

open Complex PairChart PairWeight FormalMultilinearSeries Filter
open scoped Topology ContDiff

def series (j : ℕ) (n : ℕ) := (-1:ℝ)^n / (Nat.factorial (2*n+j) : ℝ)
def sum (j : ℕ) : ℝ → ℝ := ofScalarsSum (series j)

private theorem expansion (j : ℕ) :
    HasFPowerSeriesAt (sum j) (ofScalars ℝ (series j)) 0 := by
  have hb := (ofScalars ℝ (series j)).le_radius_of_bound 1 (r := 1) (by
    intro n
    rw [ofScalars_norm]
    simp [series]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.factorial_pos (2*n+j))
  exact ((ofScalars ℝ (series j)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by simp) hb)).hasFPowerSeriesAt

theorem analytic (j : ℕ) : AnalyticAt ℝ (sum j) 0 := (expansion j).analyticAt

theorem cosine (t : ℝ) : sum 0 (t^2) = Real.cos t := by
  rw [sum, ofScalars_sum_eq, Real.cos_eq_tsum]
  apply tsum_congr
  intro n
  simp only [smul_eq_mul, series, Nat.add_zero, ← pow_mul]
  ring

theorem sinc (t : ℝ) : sum 1 (t^2) = Real.sinc t := by
  by_cases ht : t = 0
  · simp [ht, sum, series]
  rw [sum, ofScalars_sum_eq, Real.sinc_of_ne_zero ht, Real.sin_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro n
  simp only [smul_eq_mul, series, pow_succ]
  field_simp
  rw [pow_mul]

def center (γ z Q : ℝ) := ((2*Q/3) * ((1 - unit γ)⁻¹).im - z) / 2

def pairGap (Q : ℝ) : ℂ := 2 * (1 - (sum 0 (2*Q/3) : ℂ))

def pairProduct (r : ℂ) (γ z Q : ℝ) :=
  (r - unit (center γ z Q))^2 + r * unit (center γ z Q) * pairGap Q

def reduced (σ γ b z Q : ℝ) :=
  let r : ℂ := Real.sqrt (1+σ*b)
  2 * (r - unit (center γ z Q)) + unit (center γ z Q) * pairGap Q +
    pairProduct r γ z Q * (r - unit γ)⁻¹

def weight (k : ℂ) (σ γ b z Q : ℝ) :=
  let r : ℂ := Real.sqrt (1+σ*b)
  ((‖r-unit γ‖^2 : ℝ) : ℂ)^k * ((‖pairProduct (unit γ) γ z Q‖^2 : ℝ) : ℂ) *
    ((sum 1 (2*Q/3) ^ 2 : ℝ) : ℂ)

theorem center_eq (a t γ : ℝ) : center γ (z a t γ) (q t) = a := by
  unfold center z q
  ring

theorem gap_eq (t : ℝ) : pairGap (q t) = gap t := by
  rw [pairGap, show 2*q t/3 = t^2 by unfold q; ring, cosine, ofReal_cos]
  rfl

/-- The smooth expressions represent the original pair chart exactly. -/
theorem exact_chart (k : ℂ) (σ γ b a t : ℝ) :
    reduced σ γ b (z a t γ) (q t) = raw (Real.sqrt (1+σ*b)) a t γ ∧
    weight k σ γ b (z a t γ) (q t) = amplitude k (Real.sqrt (1+σ*b)) a t γ := by
  simp only [reduced, weight, pairProduct, gap_eq, center_eq,
    show 2*q t/3 = t^2 by unfold q; ring, sinc, raw, product, div_eq_mul_inv]
  exact ⟨trivial,rfl⟩

abbrev Coordinates := ℝ × ℝ × ℝ

private theorem smooth_sum (j : ℕ) :
    ContDiffAt ℝ ∞ (fun x : Coordinates => sum j (2*x.2.2/3)) 0 := by
  have h : ContDiffAt ℝ ∞ (sum j) (2*(0:Coordinates).2.2/3) := by
    simpa using (analytic j).contDiffAt (n := ∞)
  exact h.comp (f := fun x : Coordinates => 2*x.2.2/3) _ (by fun_prop)

private theorem smooth_radius (σ : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Coordinates => (Real.sqrt (1+σ*x.1) : ℂ)) 0 := by
  have h : ContDiffAt ℝ ∞ (fun x : Coordinates => Real.sqrt (1+σ*x.1)) 0 := by
    apply ContDiffAt.sqrt (by fun_prop)
    simp
  exact ofRealCLM.contDiff.contDiffAt.comp _ h

@[local fun_prop] private theorem cast_smooth (r : ℝ) : ContDiffAt ℝ ∞ Complex.ofReal r :=
  ofRealCLM.contDiff.contDiffAt

private theorem smooth_unit (γ : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Coordinates => unit (center γ x.2.1 x.2.2)) 0 := by
  simp only [unit_exp, center]
  fun_prop

private theorem smooth_gap :
    ContDiffAt ℝ ∞ (fun x : Coordinates => pairGap x.2.2) 0 := by
  unfold pairGap
  have h := smooth_sum 0
  fun_prop

theorem smooth_reduced {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) (σ : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Coordinates => reduced σ γ x.1 x.2.1 x.2.2) 0 := by
  have hr := smooth_radius σ
  have hu := smooth_unit γ
  have hg := smooth_gap
  have hn : (((Real.sqrt (1 + σ*(0:Coordinates).1):ℝ):ℂ) - unit γ) ≠ 0 := by
    simpa using sub_ne_zero.mpr hγ
  exact ((contDiffAt_const.mul (hr.sub hu)).add (hu.mul hg)).add
    ((((hr.sub hu).pow 2).add ((hr.mul hu).mul hg)).mul ((hr.sub contDiffAt_const).inv hn))

private theorem smooth_normSq {f : Coordinates → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun x => ((‖f x‖^2:ℝ):ℂ)) 0 := by
  simp only [Complex.sq_norm, ← Complex.mul_conj]
  exact hf.mul (conjCLE.contDiff.contDiffAt.comp _ hf)

theorem smooth_weight {γ : ℝ} (hγ : (1:ℂ) ≠ unit γ) (σ : ℝ) (k : ℂ) :
    ContDiffAt ℝ ∞ (fun x : Coordinates => weight k σ γ x.1 x.2.1 x.2.2) 0 := by
  have hr := smooth_radius σ
  have hu := smooth_unit γ
  have hg := smooth_gap
  have hc : ContDiffAt ℝ ∞ (fun _ : Coordinates => unit γ) 0 := contDiffAt_const
  have hp := smooth_normSq (hr.sub hc)
  have hp' : AnalyticAt ℂ (fun x : ℂ => x ^ k)
      ((‖((Real.sqrt (1+σ*(0:Coordinates).1):ℝ):ℂ) - unit γ‖^2:ℝ):ℂ) := by
    have hd : DifferentiableOn ℂ (fun x : ℂ => x ^ k) slitPlane := fun x hx =>
      (Complex.hasStrictDerivAt_cpow_const hx).hasDerivAt.differentiableAt.differentiableWithinAt
    apply hd.analyticAt
    apply isOpen_slitPlane.mem_nhds
    apply ofReal_mem_slitPlane.mpr
    simp only [Prod.fst_zero, mul_zero, add_zero, Real.sqrt_one, ofReal_one]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ)) _
  have h₁ := (hp'.restrictScalars (𝕜 := ℝ)).contDiffAt.comp (0:Coordinates) hp
  have h₂ := smooth_normSq (((hc.sub hu).pow 2).add ((hc.mul hu).mul hg))
  have h₃ := ofRealCLM.contDiff.contDiffAt.comp (0:Coordinates) ((smooth_sum 1).pow 2)
  exact (h₁.mul h₂).mul h₃

theorem dslope_zero : dslope (sum 0) 0 0 = -1/2 := by
  rw [dslope_same, (expansion 0).deriv]
  change ofScalars ℝ (series 0) 1 (fun _ => (1:ℝ)) = _
  rw [ofScalars_apply_eq]
  norm_num [series, Nat.factorial]

theorem smooth_slope : ContDiffAt ℝ ∞ (dslope (sum 0) 0) 0 :=
  (expansion 0).has_fpower_series_dslope_fslope.analyticAt.contDiffAt
end Cue.PairSmooth
