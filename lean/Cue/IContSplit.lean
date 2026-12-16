import Cue.Endpoint
import Cue.IContBase

/-! # The endpoint of a compact half-plane integral

We separate a smooth endpoint from a possibly singular but integrable
interior, so the zeros in the interior cause no restriction in w.
-/
noncomputable section
namespace Cue.IContSplit

open IContBase InnerFactor MeasureTheory Set Filter Mellin Endpoint
open scoped Topology ContDiff

def Extends (f g : ℂ → ℂ) := Meromorphic g ∧
  (∀ w : ℂ, (∀ n : ℕ, w + n ≠ 0) → AnalyticAt ℂ g w) ∧
  (∀ n : ℕ, ∃ c : ℂ, HasResidue g (-↑n) c) ∧
  (∀ w : ℂ, 0 < w.re → f w = g w)

variable {f g a d : ℂ → ℂ}

theorem Extends.add (h : Extends f g) (h' : Extends a d) :
    Extends (fun w => f w + a w) (fun w => g w + d w) := by
  refine ⟨fun w => (h.1 w).add (h'.1 w),fun w hw => (h.2.1 w hw).add (h'.2.1 w hw),?_,
    fun w hw => by dsimp only; rw [h.2.2.2 w hw,h'.2.2.2 w hw]⟩
  intro n
  obtain ⟨c,hc⟩ := h.2.2.1 n
  obtain ⟨c',hc'⟩ := h'.2.2.1 n
  exact ⟨_,hc.add hc'⟩

theorem Extends.mul (h : Extends f g) (ha : Differentiable ℂ a) :
    Extends (fun w => a w * f w) (fun w => a w * g w) := by
  refine ⟨fun w => (ha.analyticAt w).meromorphicAt.mul (h.1 w),
    fun w hw => (ha.analyticAt w).mul (h.2.1 w hw),?_,
    fun w hw => by dsimp only; rw [h.2.2.2 w hw]⟩
  intro n
  obtain ⟨c,t,ht,he,hp⟩ := h.2.2.1 n
  refine ⟨a (-↑n)*c,_,(ha.analyticAt _).mul ht,by simp [he],?_⟩
  filter_upwards [hp] with w hw
  simp [hw,mul_left_comm]

theorem Extends.congr (h : Extends f g) (he : ∀ w : ℂ, 0 < w.re → a w = f w) :
    Extends a g := ⟨h.1,h.2.1,h.2.2.1,fun w hw => (he w hw).trans (h.2.2.2 w hw)⟩

def weight (w : ℂ) (f : Z → ℂ) (z : Z) := (z.1:ℂ)^(w-1) * f z
def integralW (f : Z → ℂ) (w : ℂ) := ∫ z, weight w f z ∂halfPlane

def Interior (f : Z → ℂ) (w : ℂ) :=
  Haar.powerIntegral halfPlane region (fun z => max (1/4:ℝ) z.1)
    (fun z => (1-cut z.1)*f z) (w-1)

def AC (f F : Z → ℂ) := fun w => ac (profile (truncated F)) w + Interior f w

variable {f₀ F : Z → ℂ} {w : ℂ}

theorem interior_entire (hi : Integrable f₀ halfPlane) (w : ℂ) :
    AnalyticAt ℂ (Interior f₀) w := by
  have hm : Continuous (fun z : Z => 1-cut z.1) :=
    continuous_const.sub (smooth_cut.continuous.comp continuous_fst)
  obtain ⟨C,hC⟩ := compact_region.exists_bound_of_continuousOn hm.continuousOn
  have hf : IntegrableOn (fun z => (1-cut z.1)*f₀ z) region halfPlane :=
    hi.integrableOn.bdd_mul hm.aestronglyMeasurable
      ((ae_restrict_mem compact_region.measurableSet).mono fun z hz => hC z hz)
  exact (Haar.analytic_power (k := w-1) compact_region (continuous_const.max continuous_fst) hf
    (.inr (fun z _ => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ z.1))))).comp
      (f := fun z : ℂ => z-1) (analyticAt_id.sub analyticAt_const)

def Off (f : Z → ℂ) := ∀ z : Z, 0 < z.1 → z ∉ region → f z = 0
def Match (f F : Z → ℂ) := ∀ z : Z, 0 < z.1 → z.1 ≤ 1/2 → z.2 ∈ line → f z = F z

theorem away_eq (ho : Off f₀) (w : ℂ) :
    (∫ z, (1-cut z.1) * weight w f₀ z ∂halfPlane) = Interior f₀ w := by
  rw [Interior,Haar.powerIntegral,← integral_indicator compact_region.measurableSet]
  apply integral_congr_ae
  filter_upwards [ConeMajorant.almost 1] with z hz
  by_cases hx : z ∈ region
  · rw [indicator_of_mem hx]
    rcases le_total (1/4:ℝ) z.1 with hy|hy
    · rw [max_eq_right hy,weight,mul_left_comm]
    · simp [at_zero (show |z.1| ≤ 1/4 by rwa [abs_of_pos hz.1])]
  simp [indicator_of_notMem hx,weight,ho z hz.1 hx]

theorem near_eq (ho : Off f₀) (hm : Match f₀ F) (w : ℂ) :
    (fun z => cut z.1 * weight w f₀ z) =ᵐ[halfPlane]
      (Ioc (0:ℝ) 1 ×ˢ line).indicator (weight w (truncated F)) := by
  filter_upwards [ConeMajorant.almost 1] with z hz
  by_cases ht : z.2 ∈ line
  · rcases le_or_gt z.1 (1/2) with hy|hy
    · rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) 1 ×ˢ line from
        ⟨⟨hz.1,by linarith⟩,ht⟩),weight,weight,hm z hz.1 hy ht,truncated,mul_left_comm]
    · have hh := at_large (show 1/2 ≤ |z.1| by rw [abs_of_pos hz.1]; exact hy.le)
      by_cases hx : z ∈ Ioc (0:ℝ) 1 ×ˢ line
      · simp [indicator_of_mem hx,weight,truncated,hh]
      simp [indicator_of_notMem hx,hh]
  have hx : z ∉ region := fun h => ht h.2
  have hx' : z ∉ Ioc (0:ℝ) 1 ×ˢ line := fun h => ht h.2
  simp [indicator_of_notMem hx',weight,ho z hz.1 hx]

theorem agreement (hf : Near F) (ho : Off f₀) (hm : Match f₀ F)
    (hi : Integrable (weight w f₀) halfPlane) (hw : 0 < w.re) :
    integralW f₀ w = AC f₀ F w := by
  have hc : Integrable (fun z => cut z.1 * weight w f₀ z) halfPlane := by
    apply hi.bdd_mul (smooth_cut.continuous.comp continuous_fst).aestronglyMeasurable (c := 1)
    filter_upwards with z
    change ‖cut z.1‖ ≤ (1 : ℝ)
    rw [cut,Complex.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hd : Integrable (fun z => (1-cut z.1) * weight w f₀ z) halfPlane := by
    simpa only [sub_mul,one_mul,Pi.sub_def] using hi.sub hc
  rw [AC,ac_eq_raw (smooth_profile (smooth_truncated hf)) hw, ← away_eq ho]
  have he : integralW f₀ w = (∫ z, cut z.1 * weight w f₀ z ∂halfPlane) +
      (∫ z, (1-cut z.1) * weight w f₀ z ∂halfPlane) := by
    rw [← integral_add hc hd,integralW]
    simp only [sub_mul,one_mul,add_sub_cancel]
  rw [he,add_left_inj,integral_congr_ae (near_eq ho hm w),
    integral_indicator (measurableSet_Ioc.prod (show MeasurableSet line from measurableSet_Icc))]
  have hu := (integrable_indicator_iff (measurableSet_Ioc.prod (show MeasurableSet line from measurableSet_Icc))).mp
    (hc.congr (near_eq ho hm w))
  rw [halfPlane, setIntegral_prod _ hu,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    Endpoint.raw,intervalIntegral.integral_of_le zero_le_one]
  simp only [weight, integral_const_mul,profile]

theorem extends_integral (hf : Near F) (ho : Off f₀) (hm : Match f₀ F)
    (hi : ∀ w : ℂ, 0 < w.re → Integrable (weight w f₀) halfPlane) :
    Extends (integralW f₀) (AC f₀ F) := by
  have h₁ : Integrable f₀ halfPlane := by
    have h : weight 1 f₀ = f₀ := by funext z; simp [weight]
    exact h ▸ hi 1 (by norm_num)
  have hd := smooth_profile (smooth_truncated hf)
  refine ⟨fun w => (ac_meromorphic hd w).add (interior_entire h₁ w).meromorphicAt,
    fun w hw => (ac_regular hd hw).add (interior_entire h₁ w),
    fun n => ⟨_,(residue_nonpos hd n).add (zero_residue (interior_entire h₁ _))⟩,
    fun w hw => agreement hf ho hm (hi w hw) hw⟩

end Cue.IContSplit
