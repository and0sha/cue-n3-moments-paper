import Cue.WallCenter

/-! # The full triple chart with its three Jacobians
This substitution is valid in the strip of joint absolute convergence
at every radius outside the common exceptional null set. -/
noncomputable section
namespace Cue.WallCayley
open WallCut WallSmooth WallCenter MeasureTheory Filter Set Torus Physical
open ZeroLocus hiding B D weight kernel
open CayleyWeyl
open scoped Topology ContDiff Real ENNReal NNReal

def j (x : ℝ) := 2/(1+x^2)
def J (a : Angles) := j a.1 * (j a.2.1 * j a.2.2)
def ν := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (j x))

theorem j_pos (x : ℝ) : 0 < j x := by unfold j; positivity
theorem j_meas : Measurable j := by unfold j; fun_prop
theorem J_meas : Measurable J :=
  (j_meas.comp measurable_fst).mul
    ((j_meas.comp measurable_snd.fst).mul (j_meas.comp measurable_snd.snd))

theorem image : θ '' univ = arc := by
  ext t
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨by unfold θ; linarith [Real.neg_pi_div_two_lt_arctan x],
      by unfold θ; linarith [Real.arctan_lt_pi_div_two x]⟩
  · rintro ⟨hl,hr⟩
    refine ⟨Real.tan (t/2),trivial,?_⟩
    rw [θ, Real.arctan_tan (by linarith) (by linarith)]
    ring

theorem preserve : MeasurePreserving θ ν (volume.restrict arc) := by
  have hm : Measurable θ := (continuous_iff_continuousAt.mpr
    (fun x => (jacobian x).continuousAt)).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,ν,withDensity_apply _ (hm hs),← lintegral_indicator_one hs]
  have hi : InjOn θ univ := fun x _ y _ he =>
    Real.arctan_injective (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (f := θ) (f' := j) (fun x _ => (jacobian x).hasDerivWithinAt) hi (s.indicator 1)
  rw [image,setLIntegral_univ] at he
  rw [he,← lintegral_indicator (hm hs)]
  apply lintegral_congr
  intro x
  by_cases hx : θ x ∈ s <;> simp [hx,abs_of_pos (j_pos _)]

theorem density :
    ν.prod (ν.prod ν) =
      volume.withDensity (fun p : Angles => ((J p).toNNReal:ℝ≥0∞)) := by
  rw [ν,prod_withDensity j_meas.ennreal_ofReal j_meas.ennreal_ofReal,
    prod_withDensity j_meas.ennreal_ofReal
      (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (j z.1) * ENNReal.ofReal (j z.2)) from (j_meas.ennreal_ofReal.comp measurable_fst).mul (j_meas.ennreal_ofReal.comp measurable_snd)),
    Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext p
  change _ = ENNReal.ofReal (j p.1 * (j p.2.1 * j p.2.2))
  rw [ENNReal.ofReal_mul (j_pos _).le,ENNReal.ofReal_mul (j_pos _).le]

theorem preserve_cube : MeasurePreserving (coord θ)
    (volume.withDensity (fun p : Angles => ((J p).toNNReal:ℝ≥0∞))) (volume.restrict block) := by
  letI : SigmaFinite ν := preserve.sigmaFinite
  rw [← density,block,WallCenter.prod]
  exact preserve.prod (preserve.prod preserve)

theorem substitution {f : Angles → ℂ} (hi : IntegrableOn f block) :
    Integrable (fun p : Angles => (J p:ℂ) * f (coord θ p)) ∧
    (∫ a in block, f a) = ∫ p : Angles, (J p:ℂ) * f (coord θ p) := by
  have he (p : Angles) (z : ℂ) : (J p).toNNReal • z = (J p:ℂ)*z := by
    have hn : 0 ≤ J p := mul_nonneg (j_pos _).le (mul_nonneg (j_pos _).le (j_pos _).le)
    change (↑(J p).toNNReal : ℝ) • z = _
    rw [Real.coe_toNNReal _ hn,Complex.real_smul]
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul J_meas.real_toNNReal).mp
      (preserve_cube.integrable_comp_of_integrable hi)
    simpa only [he, Function.comp_apply] using h
  · have ha := integral_map preserve_cube.measurable.aemeasurable
      (f := f) (by rw [preserve_cube.map_eq]; exact hi.aestronglyMeasurable)
    rw [preserve_cube.map_eq,integral_withDensity_eq_integral_smul J_meas.real_toNNReal] at ha
    simpa only [he] using ha

def chart (h : ℝ) (k : ℂ) (s : ℝ) (p : Angles) :=
  (J p:ℂ) * kernel (triple h) k s (coord θ p)

theorem triple_change (h : ℝ) {s : ℝ} {k : ℂ} (hi : IntegrableOn (weight k s) cube) :
    Integrable (chart h k s) ∧
    moment (triple h) k s = normFactor * ∫ p : Angles, chart h k s p := by
  obtain ⟨hi',he⟩ := centered (smooth_triple h).continuous (triple_wrap h) hi
  obtain ⟨hj,hc⟩ := substitution hi'
  exact ⟨hj,he.trans (congrArg (normFactor * ·) hc)⟩

end Cue.WallCayley
