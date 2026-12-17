import Cue.InteriorEquation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax

/-! # Removing a parameter zero in a smooth family

Uniformity in the real variable on a small parameter circle passes to
its interior by the maximum principle. This supplies joint continuity
of a divided difference even at a removable singularity. -/
noncomputable section
namespace Cue.JetSlope
open Complex Filter Set Metric AngleJet
open scoped ContDiff Topology

structure Good (U : Set ℂ) (V : Set ℝ) (F : Family) : Prop where
  par : ∀ s ∈ V, AnalyticOnNhd ℂ (fun z => F z s) U
  joint : ∀ z ∈ U, ∀ s ∈ V, ContinuousAt (Function.uncurry F) (z,s)

def lower (a : ℂ) (F : Family) (z : ℂ) (s : ℝ) :=
  dslope (fun k => F k s) a z

variable {U : Set ℂ} {V : Set ℝ} {F G : Family} {a z : ℂ} {s : ℝ}

theorem off (F : Family) {a z : ℂ} (hne : z ≠ a) :
    lower a F z = fun t => (F z t - F a t) / (z-a) := by
  funext t
  rw [lower,dslope_of_ne _ hne,slope_def_field]

theorem analytic (hf : Good U V F) (ha : a ∈ U) (hs : s ∈ V) :
    AnalyticOnNhd ℂ (fun z => lower a F z s) U := by
  intro z hz
  by_cases he : z = a
  · subst z
    obtain ⟨_,h⟩ := hf.par s hs a ha
    exact h.has_fpower_series_dslope_fslope.analyticAt
  have h := ((hf.par s hs z hz).sub (analyticAt_const (v := F a s))).div
    (analyticAt_id.sub (analyticAt_const (v := a))) (sub_ne_zero.mpr he)
  apply h.congr
  filter_upwards [eventually_ne_nhds he] with w hw
  rw [off F hw]
  rfl

theorem joint_off (hf : Good U V F) (ha : a ∈ U) (hz : z ∈ U) (hs : s ∈ V) (hn : z ≠ a) :
    ContinuousAt (Function.uncurry (lower a F)) (z,s) := by
  have hh : ContinuousAt (fun p : ℂ × ℝ => F a p.2) (z,s) :=
    (hf.joint _ ha _ hs).comp (x := (z,s)) (f := fun p : ℂ × ℝ => (a,p.2)) (continuous_const.prodMk continuous_snd).continuousAt
  apply (((hf.joint z hz s hs).sub hh).div
    (continuousAt_fst.sub (continuousAt_const (y := a))) (sub_ne_zero.mpr hn)).congr
  filter_upwards [(continuousAt_fst (p := (z,s))).eventually (eventually_ne_nhds hn)] with p hp
  simp only [Function.uncurry,off F hp,Pi.div_apply]

theorem circle (hf : Good U V F) (ha : a ∈ U) (hs : s ∈ V)
    {r ε : ℝ} (hr : 0 < r) (hi : closedBall a r ⊆ U) (he : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ z ∈ sphere a r, ‖lower a F z t - lower a F z s‖ ≤ ε := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro z hz
  have hn : z ≠ a := dist_pos.mp (by rwa [mem_sphere.mp hz])
  have hc := joint_off hf ha (hi (sphere_subset_closedBall hz)) hs hn
  have h₁ : ContinuousAt (fun p : ℝ × ℂ => lower a F p.2 p.1) (s,z) :=
    hc.comp (x := (s,z)) (f := Prod.swap) continuous_swap.continuousAt
  have h₂ : ContinuousAt (fun p : ℝ × ℂ => lower a F p.2 s) (s,z) :=
    hc.comp (x := (s,z)) (f := fun p : ℝ × ℂ => (p.2,s)) (continuous_snd.prodMk continuous_const).continuousAt
  exact (((h₁.sub h₂).norm.eventually (gt_mem_nhds (by simpa using he :
    ‖lower a F z s - lower a F z s‖ < ε))).mono fun _ h => le_of_lt h)

theorem center (hu : IsOpen U) (hv : IsOpen V) (hf : Good U V F)
    (ha : a ∈ U) (hs : s ∈ V) : ContinuousAt (Function.uncurry (lower a F)) (a,s) := by
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds ha)
  have he := (analytic hf ha hs a ha).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h' := half_pos hε
  have h₁ : ∀ᶠ z in 𝓝 a, dist (lower a F z s) (lower a F a s) < ε/2 :=
    Metric.tendsto_nhds.mp he (ε/2) h'
  rw [nhds_prod_eq]
  filter_upwards [Eventually.prod_mk (h₁.and (eventually_mem_set.mpr (closedBall_mem_nhds a hr)))
    ((circle hf ha hs hr hi h').and (hv.eventually_mem hs))] with p hp
  obtain ⟨⟨hd,hz⟩,hc,ht⟩ := hp
  have hf' : DifferentiableOn ℂ (fun z => lower a F z p.2 - lower a F z s) (closedBall a r) :=
    fun z h => ((analytic hf ha ht z (hi h)).sub
      (analytic hf ha hs z (hi h))).differentiableAt.differentiableWithinAt
  have hb : ‖lower a F p.1 p.2 - lower a F p.1 s‖ ≤ ε/2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf'.diffContOnCl_ball (Subset.refl _)) (by rwa [frontier_ball _ hr.ne'])
      (by rwa [closure_ball _ hr.ne'])
  rw [← dist_eq_norm] at hb
  exact lt_of_le_of_lt (dist_triangle _ (lower a F p.1 s) _)
    (lt_of_lt_of_eq (add_lt_add_of_le_of_lt hb hd) (add_halves ε))

theorem Good.lowered (hf : Good U V F) (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ U) :
    Good U V (lower a F) := by
  refine ⟨fun _ hs => analytic hf ha hs,fun z hz s hs => ?_⟩
  by_cases he : z = a
  · subst z
    exact center hu hv hf ha hs
  · exact joint_off hf ha hz hs he

end Cue.JetSlope
