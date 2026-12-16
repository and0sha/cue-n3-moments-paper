import Cue.WallPairFold

/-! # The pair chart of the original moment on the centered cube
The interval indicators are retained, so this is an exact integral
identity before any replacement of the amplitude by its face value. -/
noncomputable section
namespace Cue.WallPair
open WallCut WallSmooth WallCenter WallPairFold MeasureTheory Filter Set Torus Physical
open ZeroLocus hiding B D weight kernel
open scoped Topology

def slice (h : ℝ) (k : ℂ) (s γ : ℝ) :=
  (arc ×ˢ arc).indicator (fun p => kernel (pair h) k s (p.1,p.2,γ))

def chart (h : ℝ) (k : ℂ) (s γ Q z : ℝ) := folded (slice h k s γ) γ Q z

def integral (h : ℝ) (k : ℂ) (s γ : ℝ) :=
  ∫ Q in Ioi 0, ∫ z, chart h k s γ Q z

theorem measurable (h : ℝ) (k : ℂ) (s γ : ℝ) : Measurable (slice h k s γ) := by
  have hb : Continuous (WeylAE.B s) := by
    unfold WeylAE.B
    simp_rw [deriv_norm,fun a z => (cubic_deriv a z).deriv]
    have he : Continuous (fun p : Angles => ((0:ℝ),p)) := continuous_const.prodMk continuous_id
    exact (((continuous_const.sub (continuous_const.mul
      ((smooth_e₁ (n := 1)).continuous.comp he))).add ((smooth_e₂ (n := 1)).continuous.comp he)).norm.pow _)
  have hw : Measurable (weight k s) :=
    (((Complex.measurable_ofReal.comp hb.measurable).pow measurable_const).mul
      smooth_D.continuous.measurable)
  exact ((hw.mul (Complex.measurable_ofReal.comp
    (smooth_pair h).continuous.measurable)).comp
      (show Measurable (fun p : ℝ × ℝ => (p.1,p.2,γ)) by fun_prop)).indicator
    (measurableSet_Ioo.prod measurableSet_Ioo)

theorem pair_change (h : ℝ) {k : ℂ} {s : ℝ} (hi : IntegrableOn (weight k s) cube) :
    IntegrableOn (integral h k s) arc ∧
    (∀ᵐ γ ∂volume.restrict arc, IntegrableOn (fun Q => ∫ z, chart h k s γ Q z) (Ioi 0)) ∧
    moment (pair h) k s = normFactor * ∫ γ in arc, integral h k s γ := by
  obtain ⟨hi',he⟩ := centered (smooth_pair h).continuous (pair_wrap h) hi
  have hpre : rot ⁻¹' block = block := by
    ext a
    change (a.2.1 ∈ arc ∧ a.2.2 ∈ arc ∧ a.1 ∈ arc) ↔
      (a.1 ∈ arc ∧ a.2.1 ∈ arc ∧ a.2.2 ∈ arc)
    tauto
  have hr := (WallPhysical.measure.integrableOn_comp_preimage WallPhysical.embedded).mpr hi'
  have heq := WallPhysical.measure.setIntegral_preimage_emb WallPhysical.embedded
    (kernel (pair h) k s) block
  unfold IntegrableOn at hr
  rw [hpre,block,WallCenter.prod] at hr
  rw [hpre,block,WallCenter.prod] at heq
  rw [block,WallCenter.prod,← heq,integral_prod (fun x => kernel (pair h) k s (rot x)) hr] at he
  let F := fun γ : ℝ => ∫ p : ℝ × ℝ, kernel (pair h) k s (p.1,p.2,γ)
    ∂(volume.restrict arc).prod (volume.restrict arc)
  have hslice : ∀ᵐ γ ∂volume.restrict arc,
      IntegrableOn (fun Q => ∫ z, chart h k s γ Q z) (Ioi 0) ∧ F γ = integral h k s γ := by
    filter_upwards [hr.prod_right_ae] with γ hγ
    rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hγ
    have hf : Integrable (slice h k s γ) :=
      (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr hγ
    obtain ⟨hu,ha⟩ := fold γ (measurable h k s γ) hf
    rw [slice,integral_indicator (show MeasurableSet (arc ×ˢ arc) from measurableSet_Ioo.prod measurableSet_Ioo)] at ha
    refine ⟨hu,?_⟩
    unfold F
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ha
  have ha : F =ᵐ[volume.restrict arc] integral h k s := hslice.mono (fun _ hp => hp.2)
  exact ⟨hr.integral_prod_left.congr ha,hslice.mono (fun _ hp => hp.1),
    he.trans (congrArg (normFactor * ·) (integral_congr_ae ha))⟩

end Cue.WallPair
