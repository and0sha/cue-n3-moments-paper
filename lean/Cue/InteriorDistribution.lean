import Cue.InteriorEquation

/-! # Identification of the restriction of the global distribution

On a closed interval of ordinary interior radii, integrating the continued
pointwise branch gives the meromorphic germ of the original test pairing.
The pole bound improves to one on such intervals. -/
noncomputable section
namespace Cue.InteriorDistribution
open Filter Set Complex MeasureTheory Metric AnglePhysical AngleRegional AnglePoles
open AngleEntire TestFamily Continuation
open scoped Topology ContDiff

variable {l r : ℝ} {φ : ℝ → ℂ} {k : ℂ}

def integral (l r : ℝ) (φ : ℝ → ℂ) (z : ℂ) :=
  ∫ s in l..r, main z s * φ s

theorem analytical (hlr : l ≤ r) (hi : ∀ s ∈ Icc l r, inside s)
    (hc : Continuous φ) (k : ℂ) : AnalyticAt ℂ (integral l r φ) k := by
  let F (z : ℂ) (s : ℝ) := main z s * φ s
  have hj : ContinuousOn (Function.uncurry F) (closedBall k 1 ×ˢ Icc l r) := by
    intro p hp
    have hh : ContinuousAt (fun q : ℂ × ℝ => main q.1 q.2) p := by
      simpa only [AngleJet.jet,iteratedDeriv_zero] using (standard (hi _ hp.2)).joint p.1 0
    exact (hh.mul (hc.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hj
  have hm (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Ioc l r)) := by
    have hu : ContinuousOn (F z) (Ioc l r) := by
      intro s hs
      exact ((((standard (hi s (Ioc_subset_Icc_self hs))).smooth z).continuousAt).mul
        hc.continuousAt).continuousWithinAt
    exact hu.aestronglyMeasurable measurableSet_Ioc
  have hb : ∀ᵐ s ∂volume.restrict (Ioc l r), ∀ z ∈ ball k 1, ‖F z s‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs z hz =>
      hC (z,s) ⟨ball_subset_closedBall hz,Ioc_subset_Icc_self hs⟩
  have hd : ∀ᵐ s ∂volume.restrict (Ioc l r), DifferentiableOn ℂ (fun z => F z s) (ball k 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    intro z _
    have hu : AnalyticAt ℂ (fun y => main y s) z := by
      simpa only [AngleJet.jet,iteratedDeriv_zero] using (standard (hi s (Ioc_subset_Icc_self hs))).analytic z 0
    exact (hu.differentiableAt.mul_const _).differentiableWithinAt
  have ha := Outer.analytic_integral isOpen_ball hm (integrableOn_const measure_Ioc_lt_top.ne)
    hd hb k (mem_ball_self one_pos)
  unfold integral
  simp_rw [intervalIntegral.integral_of_le hlr]
  exact ha

theorem zero (hlr : l ≤ r) (hi : ∀ s ∈ Icc l r, inside s) (hk : ¬ Nonpole k) (φ : ℝ → ℂ) :
    integral l r φ k = 0 := by
  rw [integral,intervalIntegral.integral_of_le hlr]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have hz := (standard (hi s (Ioc_subset_Icc_self hs))).vanish hk 0
  simp only [AngleJet.jet,iteratedDeriv_zero] at hz
  exact mul_eq_zero_of_left hz _

theorem actual_eq (l r : ℝ) (φ : ℝ → ℂ) (k : ℂ) :
    (∫ s in l..r, actual k s * φ s) = (scale k^2)⁻¹ * integral l r φ k := by
  simp only [actual,integral,mul_assoc,intervalIntegral.integral_const_mul]

theorem restriction (hl : 0 < l) (hlr : l ≤ r) (hi : ∀ s ∈ Icc l r, inside s)
    (ht : Test l r φ) (k : ℂ) :
    ∀ᶠ z in 𝓝[≠] k, (Bernstein.family hl hlr).eval z φ = ∫ s in l..r, actual z s * φ s := by
  have hm : Meromorphic (fun z => ∫ s in l..r, actual z s * φ s) := by
    simp_rw [actual_eq]
    exact fun z => (((AngleEntire.analytic z).pow 2).meromorphicAt.inv).mul
      (analytical hlr hi ht.1.continuous z).meromorphicAt
  have he := (Bernstein.meromorphic hl hlr _ ht).sub hm
  suffices ∀ᶠ z in 𝓝[≠] k, (Bernstein.family hl hlr).eval z φ -
      (∫ s in l..r, actual z s * φ s) = 0 from this.mono fun _ h => sub_eq_zero.mp h
  apply Laurent.continueFromHalfPlane he _ k
  intro z hz
  simp only [Pi.sub_apply]
  rw [Bernstein.extends_weyl hl hlr _ ht z (by linarith),sub_eq_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr]
  intro s hs
  simp only [original (safe (hi s hs)) (by linarith : -1 < z.re)]

theorem simple (hl : 0 < l) (hlr : l ≤ r) (hi : ∀ s ∈ Icc l r, inside s)
    (ht : Test l r φ) (k : ℂ) :
    ∃ u, Endpoint.HasResidue (fun z => (Bernstein.family hl hlr).eval z φ) k u := by
  have ha := analytical hlr hi ht.1.continuous k
  have hu := restriction hl hlr hi ht k
  obtain ⟨u,G,hg,he,hne⟩ := remove_one ha (fun h => zero hlr hi h φ)
  refine ⟨u,G,hg,he,?_⟩
  filter_upwards [hu,hne] with z hz hy
  rw [hz,actual_eq]
  exact hy

end Cue.InteriorDistribution
