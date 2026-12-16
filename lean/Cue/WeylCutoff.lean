import Cue.WeylAE
import Cue.ResidueSampled

/-! # From an asymptotic estimate at the wall to the physical Mellin jet

Use a fixed smooth cutoff inside 0 ≤ t ≤ 1/2 on either side of s = 1.
The independent local integrability and support clauses of the finite
subtraction argument follow from the Weyl integral. -/
noncomputable section
namespace Cue.WeylCutoff
open Asymptotics MeasureTheory Set Filter Frobenius ResiduePhysical ResidueNormalized
open scoped Topology ContDiff

def χ (t : ℝ) : ℂ := Real.smoothTransition (2-4*t)

theorem smooth : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem near : χ =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)] with t ht
  simp [χ,Real.smoothTransition.one_of_one_le (show 1 ≤ 2-4*t by linarith)]

theorem away {t : ℝ} (ht : 1/2 ≤ t) : χ t = 0 := by
  simp [χ,Real.smoothTransition.zero_of_nonpos (show 2-4*t ≤ 0 by linarith)]

variable {k w A : ℂ} {i : Bool} {b : ℝ} {e : Expansion} {ψ : ℝ → ℂ}

theorem absolute (i : Bool) (hk : -1 < k.re) :
    IntegrableOn (physical i χ k) (Ioi 0) := by
  let f (t : ℝ) := 1 + sign i * t
  have hs : |sign i| = 1 := by cases i <;> simp [sign]
  have hd (t : ℝ) (_ : t ∈ Icc (0:ℝ) (1/2)) :
      HasDerivWithinAt f (sign i) (Icc 0 (1/2)) t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using (((hasDerivAt_id' t).const_mul (sign i)).const_add 1)
  have hin : InjOn f (Icc 0 (1/2)) :=
    fun _ _ _ _ h => mul_left_cancel₀ (show sign i ≠ 0 by cases i <;> simp [sign]) (add_left_cancel h)
  have hsub : f '' Icc (0:ℝ) (1/2) ⊆ Icc (1/2) (3/2) := by
    rintro _ ⟨t,⟨ha,hb⟩,rfl⟩
    cases i <;> norm_num [f,sign] <;> constructor <;> linarith
  have hbase : IntegrableOn (Physical.original k) (Icc (1/2) (3/2)) := by
    simpa using (WeylStrip.physical (l := 1/2) (r := 3/2) (by norm_num) (by norm_num)
      hk (continuous_const (y := (1:ℂ)))).1
  have hu := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd hin
    (Physical.original k)).mp (hbase.mono_set hsub)
  simp only [hs,one_smul] at hu
  have hv : IntegrableOn (physical i χ k) (Icc 0 (1/2)) := by
    apply (hu.mul_continuousOn smooth.continuous.continuousOn isCompact_Icc).congr_fun _ measurableSet_Icc
    exact fun _ _ => mul_comm _ _
  apply ((integrable_indicator_iff measurableSet_Icc).mpr hv).integrableOn.congr_fun _ measurableSet_Ioi
  intro t ht
  by_cases h : t ≤ 1/2
  · exact indicator_of_mem (show t ∈ Icc (0:ℝ) (1/2) from ⟨le_of_lt ht,h⟩) _
  · rw [indicator_of_notMem (show t ∉ Icc (0:ℝ) (1/2) from fun x => h x.2)]
    simp [physical,Strip.physical,away (le_of_not_ge h)]

/-- This unconditional region lies to the right of the model strip. -/
theorem right (i : Bool) (hk : -1 < k.re) (hw : 1 ≤ w.re) :
    MellinConvergent (physical i χ k) w := by
  let g (t : ℝ) := (t:ℂ)^(w-1)
  have hme : ContinuousOn g (Ioi 0) := by
    intro t ht
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (.inr (ne_of_gt ht))).comp
      (f := id) continuousAt_id).continuousWithinAt
  have hi := absolute i hk
  simp only [MellinConvergent,smul_eq_mul]
  apply hi.norm.mono' ((hme.aestronglyMeasurable measurableSet_Ioi).mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases h : t ≤ 1
  · rw [Pi.mul_apply]
    unfold g
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (le_of_lt ht) h
      (by rw [Complex.sub_re,Complex.one_re]; linarith))
  · simp [physical,Strip.physical,away (show 1/2 ≤ t by linarith)]

theorem finite (hk : -1 < k.re)
    (h : (fun t => physical i χ k t - e.physical k t) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))) :
    ResidueWindow.finite b (physical i χ k) k e := by
  have he := (e.original hk (show 0 < (1:ℂ).re by norm_num)).1
  simp only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul] at he
  refine ⟨(absolute i hk).locallyIntegrableOn.sub he.locallyIntegrableOn,?_,h⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  simp [physical,Strip.physical,away (show 1/2 ≤ t by linarith),Expansion.physical,
    mode,indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun hx => ht.not_ge hx.2)]

theorem values (hk : k ∈ ResidueParameter.domain)
    (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (Cone.w₄ k).re) (hch : Charts (profiles k A ψ) k i χ b)
    (h : (fun t => physical i χ k t - e.physical k t) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))) :
    e.F₄ 0 = A ∧ e.F₃ 0 = radialValue i k ∧ e.F₂ 0 = pairValue i k :=
  ResidueNormalized.values hk.1 hk.2 hc hs ⟨b,hb,hch,finite hk.1 h⟩

open ResidueSequence ResidueParameter ResidueContinuation Cone Complex
open scoped Real

/-- Only samples approaching the center from the left are needed.
The cutoff and the right-hand convergence point are supplied here. -/
structure Patch (i : Bool) (k A : ℂ) (ψ : ℝ → ℂ) (b : ℝ) where
  R : ℂ → ℂ
  terms : ∀ p ∈ ResidueAvoid.window k b, ResidueOuter.Local k p R
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2*k.re-1
  samples : ∃ᶠ w in 𝓝[≠] z, w.re < z.re ∧ mellin (physical i χ k) w =
    rawModel (profiles k A ψ) k i w + R w

theorem chart (hk : k ∈ domain) (hb : b < (w₄ k).re) (h : Patch i k A ψ b) :
    Nonempty (Charts (profiles k A ψ) k i χ b) := by
  refine ResidueSampled.charts hk hb ⟨near,h.R,ResidueOuter.assemble h.terms,
    h.z,h.lower,h.upper,h.samples,.inl ⟨1,?_,right _ hk.1 (by simp)⟩⟩
  rw [one_re]
  linarith [h.upper,hk.1]

/-- Direct comparison as Mellin residues. The unscaled residue is the
same on both sides, even when it vanishes. -/
theorem residues (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re) (l : Patch true k A ψ b) (r : Patch false k A ψ b) :
    ∃ z y G H a c d e,
      ResidueContinuation.Physical true χ k b z G A a c ∧
      ResidueContinuation.Physical false χ k b y H A d e ∧
      d ≠ 0 ∧ e ≠ 0 ∧ a / d = 2 * cos (π * k) ∧ c / e = -cot (π * k) := by
  obtain ⟨hl⟩ := chart hk hb l
  obtain ⟨hr⟩ := chart hk hb r
  exact ⟨hl.z,hr.z,ResidueDirect.direct_ratios hk hc hs hb hl hr⟩

/-- Only a local error bound on each side is used to identify these
residues with coefficients of the physical expansion. -/
theorem ratios {L R : Expansion} (hk : k ∈ domain) (hc : Continuous ψ)
    (hs : ∀ x, ψ (-x) = ψ x) (hb : b < (w₄ k).re)
    (l : Patch true k A ψ b) (r : Patch false k A ψ b)
    (hl : (fun t => physical true χ k t - L.physical k t) =O[𝓝[>] 0] (fun t : ℝ => t^(-b)))
    (hr : (fun t => physical false χ k t - R.physical k t) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))) :
    L.F₄ 0 = R.F₄ 0 ∧ (A ≠ 0 → L.F₄ 0 / R.F₄ 0 = 1) ∧
    R.F₃ 0 ≠ 0 ∧ R.F₂ 0 ≠ 0 ∧
    L.F₃ 0 / R.F₃ 0 = 2 * cos (π * k) ∧ L.F₂ 0 / R.F₂ 0 = -cot (π * k) := by
  have hh := ResidueNormalized.comparison hk.1 hk.2 hc hs
    ⟨b,hb,(chart hk hb l).some,finite hk.1 hl⟩ ⟨b,hb,(chart hk hb r).some,finite hk.1 hr⟩
  exact ⟨hh.1,fun hn => by rw [hh.1,(values hk hc hs hb (chart hk hb r).some hr).1,div_self hn],hh.2⟩

end Cue.WeylCutoff
