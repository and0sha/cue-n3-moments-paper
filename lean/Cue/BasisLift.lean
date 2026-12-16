import Cue.BasisLead
import Cue.BasisLandau
import Cue.BasisZero

/-! # Pointwise holomorphy from a regularized identity
For every smaller half-plane there is one open interval of radii
just below one. Positivity recovers all angular integrals there. -/
noncomputable section
namespace Cue.BasisLift
open MeasureTheory Set Filter Complex Torus WeylAE OrdBase WallSmooth
open ZeroLocus hiding B D weight
open scoped Topology

variable {s d : ℝ} {k : ℂ}

theorem q_analytic (s : ℝ) : Differentiable ℂ (fun z => q z 6 s) := by
  simp_rw [OrdStir.top]
  exact ((EdgeParams.ev_good (Input.Q[6]!)).parameter s).mul_const _

theorem positive (s : ℝ) (hk : 0 < k.re) :
    AnalyticAt ℂ (fun z => Physical.original z s) k :=
  analyticAt_const.mul (Haar.analytic_power (μ := volume) cube_compact
    (WallTrace.continuous_slice s)
    (smooth_D.continuous.continuousOn.integrableOn_compact cube_compact) (.inl hk))

theorem agreement {G : ℂ → ℂ} (ha : ∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z)
    (he : ∀ z : ℂ, 3 < z.re → G z = q z 6 s * Physical.original z s)
    (hk : 0 < k.re) : G k = q k 6 s * Physical.original k s := by
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    fun z h => ha z (lt_trans (by norm_num) h)
  apply hG.eqOn_of_preconnected_of_eventuallyEq (g := fun z => q z 6 s * Physical.original z s)
    (fun z hz => ((q_analytic s).analyticAt z).mul (positive s hz))
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
    (show 0 < (4:ℂ).re by norm_num) _ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 3 < (4:ℂ).re by norm_num)] with z hz using he z hz

def K (d : ℝ) := (fun u : ℂ => (d:ℂ)*u) '' Metric.closedBall (1:ℂ) 2

theorem compact (d : ℝ) : IsCompact (K d) :=
  (isCompact_closedBall _ _).image (continuous_const.mul continuous_id)

theorem lower (hd : 0 < d) (hd' : d < 1) : ∀ z ∈ K d, -1 < z.re := by
  rintro _ ⟨u,hu,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have hh := Complex.abs_re_le_norm (u-1)
  rw [sub_re,one_re] at hh
  nlinarith [neg_le_abs (u.re-1)]

def V (a : Angles) := ‖Δ (0,a)‖^2

theorem integrable (hs : s < 1) (hd : 0 < d) (hd' : d < 1)
    (hn : ∀ z ∈ K d, q z 6 s ≠ 0) {G : ℂ → ℂ}
    (ha : ∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z)
    (he : ∀ z : ℂ, 3 < z.re → G z = q z 6 s * Physical.original z s)
    {b : ℝ} (hb : -d < b) (hb' : b ≤ 0) : IntegrableOn (weight b s) cube := by
  let F (u : ℂ) := G (d*u) / q (d*u) 6 s / normFactor
  have hC : normFactor ≠ 0 := by
    unfold normFactor
    exact inv_ne_zero (by exact_mod_cast (show (6:ℝ)*(2*Real.pi)^3 ≠ 0 by positivity))
  have mem {u : ℂ} (hu : ‖1-u‖ < 2) : (d:ℂ)*u ∈ K d :=
    ⟨u,Metric.mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm];exact hu.le),rfl⟩
  have hf (u : ℂ) (hu : ‖1-u‖ < 2) : AnalyticAt ℂ F u := by
    have hh := (ha _ (lower hd hd' _ (mem hu))).div
      ((q_analytic s).analyticAt _) (hn _ (mem hu))
    exact (hh.comp (f := fun z => (d:ℂ)*z) (analyticAt_const.mul analyticAt_id)).div
      analyticAt_const hC
  have hq (u : ℂ) (hu : ‖1-u‖ < 1) :
      F u = ∫ a in cube, (B s a:ℂ)^((d:ℂ)*u) * (V a:ℂ) := by
    have hr : 0 < u.re := by
      have hh := re_le_norm (1-u)
      rw [sub_re,one_re] at hh
      linarith
    have hz : 0 < ((d:ℂ)*u).re := by simpa using mul_pos hd hr
    unfold F
    rw [agreement ha he hz,mul_div_cancel_left₀ _ (hn _ (mem (by linarith)))]
    change (normFactor * ∫ a in cube, (B s a:ℂ)^((d:ℂ)*u) * (V a:ℂ)) / normFactor = _
    rw [mul_div_cancel_left₀ _ hC]
  have hv : Continuous V := ((smooth_Δ (n := 0)).continuous.comp
    (continuous_const.prodMk continuous_id)).norm.pow 2
  have hp := WallTrace.continuous_slice s
  obtain ⟨L,hL⟩ := cube_compact.exists_bound_of_continuousOn hp.continuousOn
  have hx : ∀ᵐ a ∂volume.restrict cube, 0 < B s a ∧ Real.log (B s a) ≤ L := by
    filter_upwards [ae_restrict_of_ae (BasisZero.angular hs),
      ae_restrict_mem cube_compact.measurableSet] with a hn' hm
    have ht := lt_of_le_of_ne (show 0 ≤ B s a from sq_nonneg _) hn'.symm
    have h := hL a hm
    rw [Real.norm_of_nonneg ht.le] at h
    exact ⟨ht, by linarith [Real.log_le_sub_one_of_pos ht]⟩
  have hi := BasisLandau.scale hd hp.measurable (hv.continuousOn.integrableOn_compact cube_compact)
    hv.measurable (Eventually.of_forall fun _ => sq_nonneg _) hx hf hq hb hb'
  refine hi.mono' (WallTrace.measurable _ _).aestronglyMeasurable ?_
  filter_upwards [hx] with a h
  rw [weight,norm_mul,norm_cpow_eq_rpow_re_of_pos h.1,ofReal_re,Real.rpow_def_of_pos h.1,
    D,Complex.norm_of_nonneg (sq_nonneg _)]
  exact le_rfl

theorem lift {b : ℝ} (hb : -1 < b) (hb' : b < 0) :
    ∀ᶠ s in 𝓝[<] (1:ℝ), OrdLift.Lift b s := by
  have hd : 0 < -b := by linarith
  have hd' : -b < 1 := by linarith
  filter_upwards [BasisLead.uniform (compact _) (lower hd hd'),self_mem_nhdsWithin] with s hn hs
  rintro ⟨G,ha,he⟩ k hk
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hk hb')
  have hi := integrable hs hd hd' hn ha he (b := c) (by simpa using hc) (lt_min_iff.mp hc').2.le
  exact analyticAt_const.mul (Haar.analytic_above cube_compact (WallTrace.continuous_slice s)
    ((ae_restrict_of_ae (BasisZero.angular hs)).mono fun _ h => .inl h)
    c hi (lt_min_iff.mp hc').1)

end Cue.BasisLift
