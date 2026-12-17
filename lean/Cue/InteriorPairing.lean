import Cue.InteriorLaurent

/-! # Analytic test pairings on open sets of ordinary radii

A compact support may meet several connected components. Joint
continuity is used only in a neighborhood of this support. -/
noncomputable section
namespace Cue.InteriorPairing
open Complex Filter Set Metric MeasureTheory AngleJet JetSlope JetDivision
  DistributionAxis AnglePhysical AngleEntire InteriorJets
open scoped ContDiff Topology

variable {U : Set ℂ} {S : Set ℝ} {A : Family} {a z : ℂ} {φ : Test}

def pair (A : Family) (φ : Test) (z : ℂ) := ∫ s, A z s * φ s

theorem restrict (A : Family) (φ : Test) (z : ℂ) :
    pair A φ z = ∫ s in tsupport φ, A z s * φ s := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hs => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hs))

theorem at_point (h : Good U S A) (hs : tsupport φ ⊆ S) (hz : z ∈ U) :
    ContinuousOn (fun s => A z s * φ s) (tsupport φ) := by
  intro s ht
  have hc : ContinuousAt (A z) s := (h.joint _ hz _ (hs ht)).comp
    (x := s) (f := fun t => (z,t)) (continuous_const.prodMk continuous_id).continuousAt
  exact (hc.mul φ.contDiff.continuous.continuousAt).continuousWithinAt

theorem integrable (h : Good U S A) (hs : tsupport φ ⊆ S) (hz : z ∈ U) :
    Integrable (fun s => A z s * φ s) := by
  have hi := (at_point h hs hz).integrableOn_compact (μ := volume) φ.hasCompactSupport
  exact hi.integrable_of_forall_notMem_eq_zero
    (fun _ ht => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ht))

theorem analytic (hu : IsOpen U) (h : Good U S A) (hs : tsupport φ ⊆ S) (ha : a ∈ U) :
    AnalyticAt ℂ (pair A φ) a := by
  classical
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds ha)
  let f (z : ℂ) (s : ℝ) := if z ∈ U then A z s * φ s else 0
  have hc : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hm : MeasurableSet (tsupport φ) := hc.measurableSet
  have he : ∀ z ∈ U, f z = fun s => A z s * φ s := fun z hz => by simp [f,hz]
  have hme (z : ℂ) : AEStronglyMeasurable (f z) (volume.restrict (tsupport φ)) := by
    by_cases hz : z ∈ U
    · rw [he z hz]
      exact (at_point h hs hz).aestronglyMeasurable hm
    · simp only [f,if_neg hz]
      exact aestronglyMeasurable_const
  have hj : ContinuousOn (fun p : ℂ × ℝ => A p.1 p.2 * φ p.2)
      (closedBall a r ×ˢ tsupport φ) := fun p hp =>
    ((h.joint _ (hi hp.1) _ (hs hp.2)).mul
      (φ.contDiff.continuous.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod hc).exists_bound_of_continuousOn hj
  have hd : ∀ᵐ s ∂volume.restrict (tsupport φ),
      DifferentiableOn ℂ (fun z => f z s) (ball a r) := by
    filter_upwards [ae_restrict_mem hm] with s ht z hz
    have hu' := hi (ball_subset_closedBall hz)
    apply DifferentiableAt.differentiableWithinAt
    apply ((h.par s (hs ht) z hu').differentiableAt.mul_const (φ s)).congr_of_eventuallyEq
    filter_upwards [hu.eventually_mem hu'] with w hw using congrFun (he _ hw) s
  have hb : ∀ᵐ s ∂volume.restrict (tsupport φ), ∀ z ∈ ball a r, ‖f z s‖ ≤ C := by
    filter_upwards [ae_restrict_mem hm] with s ht z hz
    rw [he z (hi (ball_subset_closedBall hz))]
    exact hC (z,s) ⟨ball_subset_closedBall hz,ht⟩
  have hy := Outer.analytic_integral isOpen_ball hme
    (integrableOn_const hc.measure_lt_top.ne) hd hb a (mem_ball_self hr)
  apply hy.congr
  filter_upwards [hu.eventually_mem ha] with w hw
  exact (congrArg (fun g : ℝ → ℂ => ∫ s in tsupport φ, g s) (he w hw)).trans
    (restrict A φ w).symm

theorem germ (hs : tsupport φ ⊆ V) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, M φ z = pair actual φ z := by
  have he : pair actual φ = fun z => (scale z^2)⁻¹ * pair main φ z := by
    funext z
    simp only [pair,actual,mul_assoc,integral_const_mul]
  have hm : Meromorphic (pair actual φ) := by
    rw [he]
    exact fun z => (((AngleEntire.analytic z).pow 2).meromorphicAt.inv).mul
      (analytic isOpen_univ regular.basic hs (mem_univ z)).meromorphicAt
  have hu : ∀ᶠ z in 𝓝[≠] a, M φ z - pair actual φ z = 0 := by
    refine Laurent.continueFromHalfPlane ((DistributionAxis.mero φ).sub hm) ?_ a
    intro z hz
    have hp : -1 < z.re := by linarith
    change M φ z - pair actual φ z = 0
    rw [sub_eq_zero,← DistributionOrder.value_of_analytic (DistributionPoles.half hp)
      _ (DistributionAxis.analytic _ hp),(DistributionPoles.agreement φ hp).2]
    change pair Physical.original φ z = _
    rw [restrict,restrict]
    exact setIntegral_congr_fun (isClosed_tsupport _).measurableSet
      (fun s ht => by rw [AnglePhysical.original (safe (hs ht)) hp])
  exact hu.mono fun _ h => sub_eq_zero.mp h

end Cue.InteriorPairing
