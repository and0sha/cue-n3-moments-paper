import Cue.MellinPositive
import Cue.EdgeMellin
import Cue.WallResidual

/-! # The Mellin transform of the physical wall

The continuation obtained from the weak equation agrees with an
absolutely convergent integral on the entire positive half-plane. -/
noncomputable section
namespace Cue.MellinWall
open Complex Filter Set MeasureTheory ResiduePhysical WeylCutoff
open scoped Topology

variable {k w : ℂ}

theorem extension (i : Bool) (hk : -1 < k.re) :
    MellinPositive.Extends (physical i χ k) (EdgeMellin.transform i k) :=
  ⟨fun _ => EdgeMellin.analytic i hk,fun _ => EdgeMellin.agreement i k⟩

theorem full (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    HasMellin (physical i χ k) w (EdgeMellin.transform i k w) :=
  MellinPositive.agrees hk ⟨_,extension i (k := (k.re:ℂ)) hk⟩ (extension i hk) hw

theorem analytic (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    AnalyticAt ℂ (mellin (physical i χ k)) w :=
  MellinPositive.analytic hk ⟨_,extension i (k := (k.re:ℂ)) hk⟩ hw

theorem unique (i : Bool) (hk : -1 < k.re) {G : ℂ → ℂ} (hG : Meromorphic G)
    (he : ∀ w : ℂ, 1 < w.re → G w = mellin (physical i χ k) w) (p : ℂ) :
    G =ᶠ[𝓝[≠] p] EdgeMellin.transform i k := by
  apply ResidueWindow.continue_on isPreconnected_univ (fun z _ => hG z)
    (fun z _ => EdgeMellin.meromorphic i hk z) (mem_univ (2 : ℂ)) _ (mem_univ p)
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 1 < (2:ℂ).re by norm_num)] with z hz
  exact (he z hz).trans (EdgeMellin.agreement i k hz).symm

open WallSmooth WallResidual WallCut WeylAE Torus MellinPositive
open ZeroLocus hiding weight B D

abbrev radial := volume.restrict (Ioi (0:ℝ))
abbrev angular := volume.restrict cube

def density (i : Bool) (k w : ℂ) (p : ℝ × Angles) :=
  (p.1:ℂ)^(w-1) * χ p.1 * weight k (side i p.1) p.2

theorem measurable (i : Bool) (k w : ℂ) : Measurable (density i k w) := by
  have hb : Continuous (fun p : ℝ × Angles => B (side i p.1) p.2) := by
    simp only [B,Physical.deriv_norm,side]
    simp_rw [fun a z => (Physical.cubic_deriv a z).deriv]
    have hh : Continuous (fun p : ℝ × Angles => (Real.sqrt (1+sign i*p.1):ℂ)) := by fun_prop
    have hm : Continuous (fun p : ℝ × Angles => ((0:ℝ),p.2)) := continuous_const.prodMk continuous_snd
    exact (((continuous_const.mul (hh.pow 2)).sub
      ((continuous_const.mul hh).mul ((smooth_e₁ (n := 1)).continuous.comp hm))).add
        ((smooth_e₂ (n := 1)).continuous.comp hm)).norm.pow 2
  exact (((Complex.measurable_ofReal.comp measurable_fst).pow measurable_const).mul
    (WeylCutoff.smooth.continuous.measurable.comp measurable_fst)).mul
    (((Complex.measurable_ofReal.comp hb.measurable).pow measurable_const).mul
      (smooth_D.continuous.measurable.comp measurable_snd))

theorem joint_real (i : Bool) {b : ℝ} (hb : -1 < b) (hw : 0 < w.re) :
    Integrable (density i b w) (radial.prod angular) := by
  apply (integrable_prod_iff (measurable _ _ _).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_of_ae (WallPhysical.almost_good i),
      ae_restrict_mem measurableSet_Ioi] with t ht hpos
    by_cases h : 1/2 ≤ t
    · simp [density,WeylCutoff.away h]
    have hs : 0 < 1 + sign i * t := by
      have ht' : 0 < t := hpos
      cases i <;> norm_num [sign] <;> linarith
    exact ((ht hs b hb).1.const_mul ((t:ℂ)^(w-1) * χ t))
  · have hi : Integrable (fun t : ℝ => (t:ℂ)^(w-1) • physical i χ b t) radial :=
      (full i (k := (b:ℂ)) hb hw).1
    apply (hi.norm.const_mul c⁻¹).congr
    filter_upwards with t
    simp only [density,smul_eq_mul,physical,Strip.physical,positive_integral,norm_mul,side,
      ofReal_mul,Complex.norm_of_nonneg c_pos.le,integral_const_mul,angular]
    rw [Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    field_simp [c_pos.ne']

theorem joint (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    Integrable (density i k w) (radial.prod angular) := by
  apply (joint_real i hk hw).mono (measurable _ _ _).aestronglyMeasurable
  filter_upwards with p
  simp only [density,weight,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (norm_bound k (show 0 ≤ B (side i p.1) p.2 from sq_nonneg _)) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem sector_integral (i : Bool) (r : ℝ) {f : Angles → ℝ} (hf : Continuous f)
    (hk : -1 < k.re) (hw : 0 < w.re) :
    HasMellin (sector r i f k) w
      (normFactor * ∫ p, density i k w p * (cut r p.1 * (f p.2:ℂ)) ∂radial.prod angular) := by
  have hm : Continuous (fun p : ℝ × Angles => cut r p.1 * (f p.2:ℂ)) :=
    ((smooth_cut r).continuous.comp continuous_fst).mul
      (continuous_ofReal.comp (hf.comp continuous_snd))
  obtain ⟨M,hM⟩ := cube_compact.exists_bound_of_continuousOn
    (continuous_ofReal.comp hf).continuousOn
  have hi := (joint i hk hw).mul_bdd hm.aestronglyMeasurable (c := M) (by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ a ∂angular, a ∈ cube from ae_restrict_mem cube_compact.measurableSet)] with p hp
    rw [norm_mul,cut,Complex.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hM _ hp))
  have he : (fun t : ℝ => (t:ℂ)^(w-1) • sector r i f k t) =
      fun t => normFactor * ∫ a, density i k w (t,a) * (cut r t * (f a:ℂ)) ∂angular := by
    funext t
    simp only [density,sector,moment,smul_eq_mul,angular]
    simp_rw [show ∀ a : Angles, (t:ℂ)^(w-1) * χ t * weight k (side i t) a * (cut r t * (f a:ℂ)) =
      ((t:ℂ)^(w-1) * χ t * cut r t) * (weight k (side i t) a * (f a:ℂ)) by intro; ring]
    rw [integral_const_mul]
    ring
  constructor
  · rw [MellinConvergent,he]
    exact hi.integral_prod_left.const_mul _
  · rw [mellin,he,integral_const_mul,integral_prod _ hi]

theorem decomposition {δ r h : ℝ} (hv : Valid δ r h) (i : Bool) (hk : -1 < k.re)
    (hw : 0 < w.re) :
    EdgeMellin.transform i k w =
      mellin (sector r i (triple h) k) w + 3 * mellin (sector r i (pair h) k) w +
        WallResidual.error δ r h i k w :=
  (full i hk hw).2.symm.trans (WallResidual.assemble hv hk hw
    ⟨(sector_integral i r (smooth_triple h).continuous hk hw).1,rfl⟩
    ⟨(sector_integral i r (smooth_pair h).continuous hk hw).1,rfl⟩).2

end Cue.MellinWall
