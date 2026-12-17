import Cue.ExteriorMeanZero
import Cue.ExteriorTaylor

/-! # A second Cauchy average, keeping w fixed

The moving and fixed averages agree on the common half-plane, by
their values far to the right. The latter keeps all integral Mellin
points fixed as the parameter moves around its circle. -/
noncomputable section
namespace Cue.ExteriorStatic
open Complex Filter Metric Set EdgeFactors ExteriorMonic ExteriorCircle ExteriorTaylor
open ExteriorStrip ResidueWindow ResiduePhysical WeylCutoff ExteriorSpectrum
open scoped Topology

structure RingData (k : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  inside : closedBall k R ⊆ strip (lower k) (upper k)
  generic : ∀ z ∈ sphere k R, Cone.Nonresonant z

variable {k p : ℂ} {R : ℝ} {n : ℕ}

theorem exists_ring (k : ℂ) : ∃ R, RingData k R := by
  obtain ⟨r,hr⟩ := exists_disc .triple k
  have h : ∀ᶠ z in 𝓝 k, z ∈ closedBall k r := closedBall_mem_nhds k hr.pos
  obtain ⟨R,hR,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (h.and (eventually_nhdsWithin_iff.mp (ExteriorContinuation.nearby k)))
  refine ⟨R,hR,fun _ hz => hr.inside (hu hz).1,?_⟩
  exact fun z hz => (hu (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hR.ne')

theorem avoid (h : RingData k R) (z : ℂ) (hz : z ∈ sphere k R) : scalar z ≠ 0 :=
  mul_ne_zero (by norm_num) (c_ne_of_nonresonant (h.generic z hz))

def fixed (k : ℂ) (R : ℝ) (n : ℕ) (w : ℂ) := Real.circleAverage (fun z => Y n z w) k R

theorem at_point (h : RingData k R) (hp : p ∈ window k n) :
    AnalyticAt ℂ (fixed k R n) p ∧
    ((∀ z ∈ sphere k R, deriv (Y n z) p = 0) → deriv (fixed k R n) p = 0) := by
  obtain ⟨hb,hc,_⟩ := contains k
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp ((open_region _).mem_nhds hp)
  have hu := isCompact_sphere k R
  have hx : sphere k R ⊆ strip (lower k) (upper k) := sphere_subset_closedBall.trans h.inside
  have h₀ (v : ℂ) (hv : v ∈ closedBall p r) : -(4*lower k+9) < v.re+n := by
    have := hi hv
    change -(4*lower k+9)+1-n < v.re at this
    linarith
  obtain ⟨C,hC⟩ := ExteriorEstimate.bounded (V := fun v _ => v) (n := n) hb hc
    (continuous_snd.sub continuous_const) hu (isCompact_closedBall p r) hx (fun _ _ => h₀)
  have ht : ContinuousOn (fun z => (scalar z ^ (n+1))⁻¹) (sphere k R) :=
    (ExteriorMonic.diff.continuous.pow _).continuousOn.inv₀ fun z hz => pow_ne_zero _ (avoid h z hz)
  obtain ⟨E,hE⟩ := hu.exists_bound_of_continuousOn ht
  have hcont (v : ℂ) (hv : v ∈ ball p r) : ContinuousOn (fun z => Y n z v) (sphere k R) := by
    refine ContinuousOn.mul ?_ ht
    intro z hz
    exact (num_k hb hc (hx hz) (differentiable_const v)
      (h₀ v (ball_subset_closedBall hv))).continuousAt.continuousWithinAt
  have hd (z : ℂ) (hz : z ∈ sphere k R) : DifferentiableOn ℂ (Y n z) (ball p r) :=
    fun _ hv => (ExteriorTaylor.analytic (hx hz)
      (hi (ball_subset_closedBall hv))).differentiableAt.differentiableWithinAt
  have hd' (z : ℂ) (hz : z ∈ sphere k R) (v : ℂ) (hv : v ∈ ball p r) : ‖Y n z v‖ ≤ C*E := by
    rw [Y,norm_mul]
    have hf := hC z hz v (ball_subset_closedBall hv)
    exact mul_le_mul hf (hE z hz) (norm_nonneg _) ((norm_nonneg _).trans hf)
  exact ⟨average (F := fun v z => Y n z v) h.pos isOpen_ball (mem_ball_self hr) hcont hd hd',
    ExteriorMeanZero.circle (F := fun v z => Y n z v) h.pos hr hcont hd hd'⟩

theorem high (h : RingData k R) (hw : threshold k < p.re) (n : ℕ) :
    fixed k R n p = D (n+1) k p * mellin (physical false χ k) p := by
  obtain ⟨hb,hc,_⟩ := contains k
  refine mean (G := fun z => D (n+1) z p * mellin (physical false χ z) p) h.pos ?_ ?_
  · exact fun z hz => ((family _ differentiable_id (differentiable_const p)).analyticAt z).mul
      (original_k hb hc (h.inside hz) hw)
  exact fun z hz => ExteriorTaylor.high (h.inside (sphere_subset_closedBall hz))
    (avoid h z hz) hw n

theorem agree (h : RingData k R) (hp : p ∈ window k n) :
    ExteriorAverage.N .triple k (ExteriorAtlas.radius k) n =ᶠ[𝓝 p] fixed k R n := by
  have ha : AnalyticOnNhd ℂ (ExteriorAverage.N .triple k (ExteriorAtlas.radius k) n)
      (window k n) := fun _ hw => ExteriorAverage.analytic (ExteriorAtlas.good k) hw
  have hb : AnalyticOnNhd ℂ (fixed k R n) (window k n) := fun _ hw => (at_point h hw).1
  let z : ℂ := ↑(threshold k+2)
  have hz : threshold k+1 < z.re := by simp only [z,ofReal_re];linarith
  have he : ExteriorAverage.N .triple k (ExteriorAtlas.radius k) n =ᶠ[𝓝 z] fixed k R n := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with v hv
    rw [ExteriorAverage.high (ExteriorAtlas.good k) hv,high h ((lt_add_one _).trans hv)]
  exact (ha.eqOn_of_preconnected_of_eventuallyEq hb (connected_region _)
    (ExteriorAtlas.contains n hz) he).eventuallyEq_of_mem ((open_region _).mem_nhds hp)

theorem zeros (hp : p ∈ window k n) (hm : 4 ≤ mult (n+1) k p) :
    ExteriorPoles.U k p n p = 0 ∧
      (5 ≤ mult (n+1) k p → deriv (ExteriorPoles.U k p n) p = 0) := by
  obtain ⟨r,h⟩ := exists_ring k
  have hx (z : ℂ) (hz : z ∈ sphere k r) :=
    cancel (h.inside (sphere_subset_closedBall hz)) (h.generic z hz) hp hm
  have he := agree h hp
  have h₀ : fixed k r n p = 0 := by
    unfold fixed
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ => 0) (by
      rw [abs_of_pos h.pos]
      exact fun z hz => (hx z hz).1), Real.circleAverage_const]
  have hv := he.eq_of_nhds.trans h₀
  constructor
  · rw [ExteriorPoles.U,hv,zero_div]
  intro h₅
  have hd := (at_point h hp).2 (fun z hz => (hx z hz).2 h₅)
  have ha := (ExteriorAverage.analytic (ExteriorAtlas.good k) hp).differentiableAt.hasDerivAt
  have hb := (ExteriorSpectrum.analytic (n+1) k p).differentiableAt.hasDerivAt
  change deriv (ExteriorAverage.N .triple k (ExteriorAtlas.radius k) n / unit (n+1) k p) p = 0
  rw [(ha.div hb (nz _ _ _)).deriv,he.deriv_eq,hd,hv]
  ring

end Cue.ExteriorStatic
