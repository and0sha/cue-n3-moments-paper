import Cue.ExteriorEstimate
import Cue.ExteriorMonic
import Mathlib.Analysis.Complex.MeanValue

/-! # Removing the leading scalar by a Cauchy mean in the parameter

The circle surrounds k and avoids the three zeros of the leading
scalar. Its radius is chosen independently of w and the shift depth.
The moving argument is w + root f z - root f k. -/
noncomputable section
namespace Cue.ExteriorCircle
open Complex Filter Metric Set MeasureTheory EdgeFactors EdgeResidue ExteriorMonic
open ExteriorStrip ExteriorEstimate AbsoluteForm ResidueWindow
open scoped Topology Real

def threshold (k : ℂ) := -(4*lower k+9)+1
def window (k : ℂ) (n : ℕ) := region (threshold k - n)

structure Disc (f : Face) (k : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  inside : closedBall k R ⊆ strip (lower k) (upper k)
  shift : ∀ z ∈ closedBall k R, -1 < (root f z - root f k).re
  avoid : ∀ z ∈ sphere k R, scalar z ≠ 0
  regular : Q f k ≠ 0 → ∀ z ∈ closedBall k R, Q f z ≠ 0

variable {k w : ℂ} {R : ℝ} {f : Face} {n : ℕ}

theorem exists_disc (f : Face) (k : ℂ) : ∃ R, Disc f k R := by
  obtain ⟨_,_,hk⟩ := contains k
  have hi : ∀ᶠ z in 𝓝 k, z ∈ strip (lower k) (upper k) :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds hk
  have hs : ∀ᶠ z in 𝓝 k, -1 < (root f z - root f k).re :=
    (continuous_re.comp ((diff_root f).continuous.sub continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simp))
  have ha : ∀ᶠ z in 𝓝 k, z ≠ k → scalar z ≠ 0 :=
    eventually_nhdsWithin_iff.mp (nearby k)
  have hq : ∀ᶠ z in 𝓝 k, Q f k ≠ 0 → Q f z ≠ 0 := by
    by_cases h : Q f k = 0
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact ((analyticQ f).continuous.continuousAt.eventually_ne h).mono fun _ he _ => he
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp (hi.and (hs.and (ha.and hq)))
  refine ⟨r,hr,fun _ hz => (he hz).1,fun _ hz => (he hz).2.1,?_,
    fun h _ hz => (he hz).2.2.2 h⟩
  intro z hz
  exact (he (sphere_subset_closedBall hz)).2.2.1 (ne_of_mem_sphere hz hr.ne')

theorem room (h : Disc f k R) (hw : w ∈ window k n) {z : ℂ} (hz : z ∈ closedBall k R) :
    -(4*lower k+9) < (move f k w z).re + n := by
  change -(4*lower k+9)+1-n < w.re at hw
  rw [move,add_re]
  linarith [h.shift z hz]

theorem mean {F G : ℂ → ℂ} (hr : 0 < R) (h : AnalyticOnNhd ℂ G (closedBall k R))
    (he : EqOn F G (sphere k R)) : Real.circleAverage F k R = G k := by
  rw [Real.circleAverage_congr_sphere (f₂ := G) (by rwa [abs_of_pos hr])]
  apply circleAverage_of_differentiable_on_off_countable countable_empty
  · rw [abs_of_pos hr];exact h.continuousOn
  rw [abs_of_pos hr]
  exact fun z hz => (h z (ball_subset_closedBall hz.1)).differentiableAt

theorem average {F : ℂ → ℂ → ℂ} {U : Set ℂ} {C : ℝ} (hr : 0 < R)
    (hu : IsOpen U) (hw : w ∈ U)
    (hc : ∀ v ∈ U, ContinuousOn (F v) (sphere k R))
    (hd : ∀ z ∈ sphere k R, DifferentiableOn ℂ (fun v => F v z) U)
    (hb : ∀ z ∈ sphere k R, ∀ v ∈ U, ‖F v z‖ ≤ C) :
    AnalyticAt ℂ (fun v => Real.circleAverage (F v) k R) w := by
  classical
  let G (v : ℂ) (t : ℝ) := if v ∈ U then F v (circleMap k R t) else 0
  have hm (v : ℂ) : AEStronglyMeasurable (G v) (volume.restrict (Ioc 0 (2*π))) := by
    by_cases hv : v ∈ U
    · simp only [G,if_pos hv]
      exact ((hc v hv).comp_continuous (continuous_circleMap _ _)
        (circleMap_mem_sphere k hr.le)).aestronglyMeasurable
    simp only [G,if_neg hv]
    exact aestronglyMeasurable_zero
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 (2*π)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hd' : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (2*π)), DifferentiableOn ℂ
      (fun v => G v t) U := by
    filter_upwards with t
    exact (hd _ (circleMap_mem_sphere k hr.le t)).congr fun _ h => if_pos h
  have hb' : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (2*π)), ∀ v ∈ U, ‖G v t‖ ≤ C := by
    filter_upwards with t
    intro v hv
    simpa only [G,if_pos hv] using hb _ (circleMap_mem_sphere k hr.le t) v hv
  have ha := Outer.analytic_integral hu hm hi hd' hb' w hw
  refine (analyticAt_const (v := (((2*π:ℝ)⁻¹):ℂ)) |>.mul ha).congr ?_
  filter_upwards [hu.mem_nhds hw] with v hv
  simp only [Real.circleAverage_def,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*π by positivity),G,if_pos hv,real_smul,Pi.mul_apply,ofReal_inv]

end Cue.ExteriorCircle
