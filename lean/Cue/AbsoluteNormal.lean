import Cue.AbsoluteBounds

/-! # Equicontinuity in the parameter, including at resonances -/
noncomputable section
namespace Cue.AbsoluteNormal
open Complex Filter Set EdgeFactors AbsoluteForm AbsoluteDominant AbsoluteBounds Metric
open scoped Topology

variable {k : ℂ} {f : Face}

theorem regular (hr : k.re ∈ region f) : Q f k ≠ 0 := by
  have h {z : ℂ} (hz : 0 < z.re) : g z ≠ 0 :=
    inv_ne_zero (Gamma_ne_zero_of_re_pos hz)
  cases f with
  | triple =>
    change k.re < -4 at hr
    exact mul_ne_zero (h (z := -2*k-9/2) (by norm_num;linarith))
      (h (z := -k-4) (by norm_num;linarith))
  | radial =>
    change -4 < k.re ∧ k.re < -5/2 at hr
    exact mul_ne_zero (mul_ne_zero (h (z := -k-5/2) (by norm_num;linarith))
      (h (z := -3*k-5) (by norm_num;linarith))) (h (z := k+4) (by norm_num;linarith))
  | pair =>
    change -5/2 < k.re ∧ k.re < -5/4 at hr
    exact mul_ne_zero (h (z := k+5/2) (by norm_num;linarith))
      (h (z := -2*k-5/2) (by norm_num;linarith))

theorem analytic (hr : k.re ∈ region f) : AnalyticAt ℂ (B f) k :=
  ((analyticP f).analyticAt k).div ((analyticQ f).analyticAt k) (regular hr)

theorem endpoints {x : ℝ} (hr : x ∈ region f) :
    (∃ a : ℝ, a < x ∧ a ∈ region f ∧ Cone.Nonresonant (a:ℂ)) ∧
    (∃ b : ℝ, x < b ∧ b ∈ region f ∧ Cone.Nonresonant (b:ℂ)) := by
  have hc : Tendsto ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ofReal_injective.ne (show a ≠ x from ha)
  have he : ∀ᶠ u in 𝓝[≠] x, u ∈ region f ∧ Cone.Nonresonant (u:ℂ) :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds ((isOpen_region f).mem_nhds hr))
      (hc.eventually (ExteriorContinuation.nearby _))
  exact ⟨((show ∀ᶠ a in 𝓝[<] x, a < x from self_mem_nhdsWithin).and
    (he.filter_mono (nhdsLT_le_nhdsNE _))).exists,
    ((show ∀ᶠ b in 𝓝[>] x, x < b from self_mem_nhdsWithin).and
    (he.filter_mono (nhdsGT_le_nhdsNE _))).exists⟩

theorem bounded (hr : k.re ∈ region f) :
    ∃ r C : ℝ, 0 < r ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ closedBall k r, ‖scaled f z t‖ ≤ C := by
  obtain ⟨⟨a,ha,hra,hna⟩,⟨b,hb,hrb,hnb⟩⟩ := endpoints hr
  have hm : {z : ℂ | z.re ∈ Ioo a b} ∈ 𝓝 k :=
    continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha hb)
  obtain ⟨r,hr',hs⟩ := nhds_basis_closedBall.mem_iff.mp hm
  have he := ((generic f hna hra).norm.add (generic f hnb hrb).norm).eventually_lt_const
    (lt_add_one _)
  refine ⟨r,‖B f a‖+‖B f b‖+1,hr',?_⟩
  filter_upwards [he,near] with t ht hu
  intro z hz
  have hx : z.re ∈ Ioo a b := hs hz
  exact (strip f hx.1 hx.2 hu.1 hu.2).trans ht.le

theorem equicontinuity (hr : k.re ∈ region f) :
    ∃ r D : ℝ, 0 < r ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ ball k r, dist (scaled f z t) (scaled f k t) ≤ D*dist z k := by
  obtain ⟨r,C,hp,hb⟩ := bounded hr
  have h : 0 < r/2 := by positivity
  refine ⟨r/2,C/(r/2),h,?_⟩
  filter_upwards [hb,near] with t hc ht
  have hd := holomorphic f ht.1 ht.2
  have hx (x : ℂ) (ha : x ∈ ball k (r/2)) :
      ‖deriv (fun z => scaled f z t) x‖ ≤ C/(r/2) := by
    have hs : closedBall x (r/2) ⊆ closedBall k r :=
      closedBall_subset_closedBall' (by have hz := mem_ball.mp ha;linarith)
    exact norm_deriv_le_of_forall_mem_sphere_norm_le h hd.diffContOnCl
      (fun z hz => hc z (hs (sphere_subset_closedBall hz)))
  intro z hz
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_ball k (r/2)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) hx (mem_ball_self h) hz

end Cue.AbsoluteNormal
