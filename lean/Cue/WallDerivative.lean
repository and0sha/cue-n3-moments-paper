import Cue.WallSharp

/-! # The exterior derivative of the physical moment at the wall

For Re k > −1/2 the integrable majorant of WallSharp with α = 1
also dominates the angular difference quotients. This proves the
first-order expansion with a coefficient given by a Weyl integral. -/
noncomputable section
namespace Cue.WallDerivative
open MeasureTheory Set Filter Torus Physical WallSmooth WeylAE Complex Asymptotics
open ZeroLocus hiding B D weight
open scoped Topology ContDiff

def density (k : ℂ) (a : Angles) :=
  (k * (B 1 a:ℂ)^(k-1) * ((deriv (fun s : ℝ => B s a) 1 : ℝ):ℂ)) * D a

def coefficient (k : ℂ) := normFactor * ∫ a in cube, density k a

theorem differentiable_base (a : Angles) :
    DifferentiableAt ℝ (fun s => B s a) 1 := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => base (s,a)) :=
    smooth_base.comp (contDiff_id.prodMk contDiff_const)
  apply (hc.differentiable (by simp) 1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)] with s hs
  exact (base_eq (le_of_lt hs) a).symm

theorem pointwise (k : ℂ) (a : Angles) :
    HasDerivAt (fun s => weight k s a) (density k a) 1 := by
  by_cases hz : B 1 a = 0
  · simp only [weight,density,WallMonotone.regular a hz,mul_zero]
    exact hasDerivAt_const _ _
  have hp : 0 < B 1 a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have hd := (differentiable_base a).hasDerivAt.ofReal_comp
  have hk := (hasDerivAt_id' (B 1 a:ℂ)).cpow_const (c := k) (ofReal_mem_slitPlane.mpr hp)
  simpa only [density,weight,mul_one,Function.comp_def] using
    (hk.comp 1 hd).mul_const (D a)

def quotient (k : ℂ) (s : ℝ) (a : Angles) :=
  (s-1)⁻¹ • (weight k s a - weight k 1 a)

theorem convergence (k : ℂ) (a : Angles) :
    Tendsto (fun s => quotient k s a) (𝓝[>] 1) (𝓝 (density k a)) := by
  have h := (pointwise k a).tendsto_slope.mono_left
    (show 𝓝[>] (1:ℝ) ≤ 𝓝[≠] 1 from nhdsWithin_mono _ fun _ hx => (show (1:ℝ) < _ from hx).ne')
  simpa only [slope_def_module,quotient] using h

theorem measurable (k : ℂ) (s : ℝ) :
    AEStronglyMeasurable (quotient k s) (volume.restrict cube) :=
  (((WallTrace.measurable k s).sub (WallTrace.measurable k 1)).aestronglyMeasurable).const_smul ((s-1)⁻¹)

variable {k : ℂ}

theorem domination (hk : -1/2 < k.re) :
    ∃ G : Angles → ℝ, IntegrableOn G cube ∧
      ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ a ∈ cube, ‖quotient k s a‖ ≤ G a := by
  obtain ⟨G,hG,h⟩ := WallSharp.majorant (k := k) (α := 1) zero_lt_one le_rfl (by linarith)
  refine ⟨G,hG,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with s hs hs'
  have hp : 1 < s := hs
  intro a ha
  have he := h s ⟨hp.le,le_of_lt hs'⟩ 1 (by simp) a ha
  rw [Real.rpow_one] at he
  rw [quotient,norm_smul,norm_inv,Real.norm_eq_abs]
  exact (inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hp.ne'))).mpr he

theorem integrable (hk : -1/2 < k.re) : IntegrableOn (density k) cube := by
  obtain ⟨G,hG,h⟩ := domination hk
  apply hG.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] (1:ℝ)) (measurable k)
    (Eventually.of_forall (convergence k)))
  filter_upwards [ae_restrict_mem cube_compact.measurableSet] with a ha
  exact le_of_tendsto (convergence k a).norm (h.mono fun _ hs => hs a ha)

theorem derivative (hk : -1/2 < k.re) :
    HasDerivWithinAt (original k) (coefficient k) (Ioi 1) 1 := by
  obtain ⟨G,hG,h⟩ := domination hk
  have he := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall (measurable k)) (h.mono fun _ hs =>
      (ae_restrict_mem cube_compact.measurableSet).mono fun _ ha => hs _ ha) hG
    (f := density k) (Eventually.of_forall (convergence k))
  have hk' : -1 < k.re := by linarith
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi (1:ℝ) \ {1} = Ioi 1 by
      ext y; exact ⟨fun h => h.1,fun h => ⟨h,(show 1 < y from h).ne'⟩⟩]
  apply (he.const_mul normFactor).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  rw [slope_def_module]
  unfold quotient
  rw [integral_smul,integral_sub (WallRate.integrable hk' hs'.le)
    (WallRate.integrable hk' le_rfl)]
  change normFactor * ((s-1)⁻¹ • ((∫ a in cube, weight k s a) - ∫ a in cube, weight k 1 a)) =
    (s-1)⁻¹ • (normFactor * (∫ a in cube, weight k s a) - normFactor * ∫ a in cube, weight k 1 a)
  rw [← mul_sub,mul_smul_comm]

theorem expansion (hk : -1/2 < k.re) :
    (fun t : ℝ => original k (1+t) - original k 1 - t • coefficient k) =o[𝓝[>] 0]
      fun t => t := by
  have ht : Tendsto (fun t : ℝ => 1+t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right _ (show 0 < t from ht)
  simpa only [Function.comp_def,add_sub_cancel_left] using
    (hasDerivWithinAt_iff_isLittleO.mp (derivative hk)).comp_tendsto ht

/-- The coefficient in the first-order expansion varies holomorphically
throughout the open half-plane of the derivative theorem. -/
theorem analytic (hk : -1/2 < k.re) : AnalyticAt ℂ coefficient k := by
  let W := fun a => ((deriv (fun s : ℝ => B s a) 1 : ℝ):ℂ) * D a
  let F := Haar.powerIntegral volume cube (B 1) W
  have hzero : ∀ᵐ a ∂volume.restrict cube, B 1 a ≠ 0 ∨ W a = 0 := by
    filter_upwards with a
    by_cases hz : B 1 a = 0
    · exact Or.inr (by simp [W,WallMonotone.regular a hz])
    · exact Or.inl hz
  obtain ⟨b,hb,hm⟩ := exists_between (lt_min hk (by norm_num : (-1:ℝ)/2 < 0))
  obtain ⟨hl,hlt⟩ := lt_min_iff.mp hm
  have hi : IntegrableOn (fun a => (B 1 a:ℂ)^((b-1:ℝ):ℂ) * W a) cube := by
    have hz : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hlt.ne
    refine ((integrable (k := (b:ℂ)) hb).const_mul (b:ℂ)⁻¹).congr ?_
    filter_upwards with a
    simp only [density,W,ofReal_sub,ofReal_one]
    field_simp
  have ha : AnalyticAt ℂ F (k-1) := Haar.analytic_above cube_compact
    (WallTrace.continuous_slice 1) hzero (b-1) hi (by simp;linarith)
  have he : coefficient = fun z : ℂ => normFactor * (z * F (z-1)) := by
    funext z
    unfold coefficient F Haar.powerIntegral
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    unfold density W
    ring
  rw [he]
  exact analyticAt_const.mul (analyticAt_id.mul
    (ha.comp (f := fun z : ℂ => z-1) (analyticAt_id.sub analyticAt_const)))

end Cue.WallDerivative
