import Cue.InnerFactor

/-!
# Integrated expansion of the moving inner kernel

The Taylor coefficients are computed on a fixed compact set of direction
cosines. They involve neither the small scale q nor the moving kernel.
The Taylor estimate is in absolute integral norm in the recentered
coordinates. The unscaled integral then has a genuine power expansion.
-/
noncomputable section
namespace Cue.InnerExpansion

open MeasureTheory Set Filter InnerCenter InnerFactor ConeInner Mellin
open scoped Topology ContDiff

variable {σ q : ℝ} {b : Z} {k w : ℂ} {H : Envelope}

def Supported (H : Envelope) :=
  ∀ q : ℝ, ∀ b ∈ params, ∀ z : Z, 0 ≤ z.1 → H (q,b,z) ≠ 0 → disk z.1 z.2

def pull (σ : ℝ) (b z : Z) : E := (b,z,dir σ z)

def jet (H : Envelope) (σ : ℝ) (k w : ℂ) (j : ℕ) (p : E) :=
  (MixedTaylor.D ((1,0) : Space))^[j] (lift H σ k w) (0,p)

def term (H : Envelope) (σ : ℝ) (k w : ℂ) (b : Z) (j : ℕ) (z : Z) :=
  (box.indicator (jet H σ k w j) (pull σ b z)) * fixed σ k w z

def poly (H : Envelope) (σ : ℝ) (k w : ℂ) (b : Z) (N : ℕ) (q : ℝ) (z : Z) :=
  ∑ j ∈ Finset.range N, MixedTaylor.coeff j q * term H σ k w b j z

def moved (H : Envelope) (σ : ℝ) (k w : ℂ) (b : Z) (q : ℝ) (z : Z) :=
  let u := center σ q b.1 b.2
  (u:ℂ) * raw H σ k w q b (u*z.1,z.2)

def coefficient (H : Envelope) (σ : ℝ) (k w : ℂ) (b : Z) (j : ℕ) :=
  (∫ z, term H σ k w b j z ∂halfPlane) / (j.factorial:ℂ)

theorem measurable_raw (hH : ContDiff ℝ ∞ H) (σ : ℝ) (k w : ℂ) (b : Z) (q : ℝ) :
    Measurable (raw H σ k w q b) := by
  have he (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x*x + y*y := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  unfold raw model
  simp_rw [he]
  apply Measurable.mul _ (hH.continuous.measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  unfold TripleCone.inside TripleCone.B TripleCone.W TripleCone.T
    TripleCone.slope TripleCone.denom TripleCone.root
  fun_prop

theorem measurable_moved (hH : ContDiff ℝ ∞ H) (σ : ℝ) (k w : ℂ) (b : Z) (q : ℝ) :
    Measurable (moved H σ k w b q) :=
  measurable_const.mul ((measurable_raw hH σ k w b q).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd))

theorem fixed_integrable (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hw : 0 < w.re) (ht : w.re < -2*k.re-1) : Integrable (fixed σ k w) halfPlane := by
  have hh := halfPlane_models hk hw ht (show (0:ℝ)<1 by norm_num)
  rcases hs with rfl|rfl
  · simpa only [fixed,one_mul] using hh.1.1
  · simpa only [fixed,neg_one_mul,← sub_eq_add_neg] using hh.2.1

theorem measurable_pull (σ : ℝ) (b : Z) : Measurable (pull σ b) := by
  unfold pull dir radius
  fun_prop

theorem term_integrable (hH : ContDiff ℝ ∞ H) (hi : Integrable (region.indicator (fixed σ k w)) halfPlane)
    (b : Z) (j : ℕ) : Integrable (term H σ k w b j) halfPlane := by
  classical
  have hc : ContinuousOn (jet H σ k w j) box := by
    intro p hp
    have hg := InnerTaylor.iterAt (smooth_lift hH σ k w p hp.2.2) ((1,0) : Space) j
    exact (hg.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hm : Measurable (box.indicator (jet H σ k w j)) :=
    hc.measurable_piecewise continuousOn_const compact_box.measurableSet
  obtain ⟨M,hM⟩ := compact_box.exists_bound_of_continuousOn hc
  have he : term H σ k w b j = (fun z => box.indicator (jet H σ k w j) (pull σ b z) *
      region.indicator (fixed σ k w) z) := by
    funext z
    by_cases hz : z ∈ region
    · rw [term,indicator_of_mem hz]
    have hx : pull σ b z ∉ box := fun h => hz h.2.1
    simp [term,indicator_of_notMem hx]
  rw [he]
  apply hi.bdd_mul ((hm.comp (measurable_pull σ b)).aestronglyMeasurable) (c := max M 0)
  filter_upwards with z
  change ‖box.indicator _ _‖ ≤ _
  by_cases h : pull σ b z ∈ box
  · rw [indicator_of_mem h]
    exact (hM _ h).trans (le_max_left _ _)
  rw [indicator_of_notMem h,norm_zero]
  exact le_max_right _ _

theorem polynomial (hH : ContDiff ℝ ∞ H) (hi : Integrable (region.indicator (fixed σ k w)) halfPlane)
    (b : Z) (N : ℕ) (q : ℝ) :
    Integrable (poly H σ k w b N q) halfPlane ∧
    (∫ z, poly H σ k w b N q z ∂halfPlane) =
      ∑ j ∈ Finset.range N, (q:ℂ)^j * coefficient H σ k w b j := by
  have h (j : ℕ) (_ : j ∈ Finset.range N) :=
    (term_integrable hH hi b j).const_mul (MixedTaylor.coeff j q)
  refine ⟨integrable_finset_sum _ h,?_⟩
  unfold poly
  rw [integral_finset_sum _ h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul,MixedTaylor.coeff,coefficient]
  ring

theorem outside (h : Supported H) (hb : b ∈ params) {z : Z}
    (hy : 0 < z.1) (hz : z ∉ region) (hu : 1/2 < center σ q b.1 b.2)
    (k w : ℂ) (N : ℕ) :
    moved H σ k w b q z = 0 ∧ poly H σ k w b N q z = 0 := by
  let u := center σ q b.1 b.2
  have he : H (q,b,u*z.1,z.2) = 0 := by
    by_contra hh
    have hd := (h q b hb (u*z.1,z.2) (mul_nonneg (show 0 ≤ u by unfold u; linarith) hy.le) hh).2
    change (u*z.1)^2+z.2^2 ≤ 4^2 at hd
    have hx : u*z.1 ≤ 4 := by nlinarith [sq_nonneg z.2]
    have hm : (1/2:ℝ)*z.1 < u*z.1 := mul_lt_mul_of_pos_right hu hy
    exact hz ⟨⟨hy.le,by linarith⟩,by nlinarith [sq_nonneg (u*z.1)],by nlinarith [sq_nonneg (u*z.1)]⟩
  have hp : pull σ b z ∉ box := fun hx => hz hx.2.1
  constructor
  · change (u:ℂ) * raw H σ k w q b (u*z.1,z.2) = _
    simp only [raw,he,mul_zero]
  · simp [poly,term,indicator_of_notMem hp]

theorem inside (hs : σ = 1 ∨ σ = -1) (hq : 0 < q)
    {z : Z} (hz : z ∈ region) (hy : 0 < z.1) (hr : 0 < radius σ z)
    (hb : b ∈ params) (hh : Regular σ q b.1 b.2 z.1) (H : Envelope) (k w : ℂ) (N : ℕ) :
    moved H σ k w b q z - poly H σ k w b N q z =
      (lift H σ k w (q,pull σ b z) -
        MixedTaylor.T (1,0) N q (lift H σ k w) (0,pull σ b z)) * fixed σ k w z := by
  have hp : pull σ b z ∈ box := ⟨hb,hz,on_circle hr⟩
  rw [show moved H σ k w b q z = fixed σ k w z * lift H σ k w (q,pull σ b z) from
    factor hs hq hh hy hr H k w, mul_comm,sub_mul]
  simp only [poly,term,indicator_of_mem hp,MixedTaylor.T,Finset.sum_mul,mul_assoc,jet]

/-- A uniform pointwise estimate against a *fixed* integrable model.
The constants work up to both faces including the joint corner. -/
theorem pointwise (hH : ContDiff ℝ ∞ H) (h : Supported H)
    (hs : σ = 1 ∨ σ = -1) (k w : ℂ) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params,
      0 < center σ q b.1 b.2 ∧ ∀ᵐ z ∂halfPlane,
        ‖moved H σ k w b q z - poly H σ k w b N q z‖ ≤ M*q^N * ‖fixed σ k w z‖ := by
  obtain ⟨δ,M,hδ,hM,_,hT⟩ := InnerTaylor.uniform compact_box
    (F := lift H σ k w) (fun p hp => smooth_lift hH σ k w p hp.2.2) N
  obtain ⟨ε,hε,he⟩ := regular σ
  refine ⟨M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with q hq hq' hq''
  intro b hb
  have hp : 0 < q := hq
  have hg := fun z hz => he b hb z hz q ⟨hp.le,le_of_lt hq''⟩
  have hu : 1/2 < center σ q b.1 b.2 := (hg (0,0) (by norm_num [region])).1
  refine ⟨lt_trans (by norm_num) hu,?_⟩
  filter_upwards [ConeMajorant.almost σ] with z hz
  by_cases hx : z ∈ region
  · have hr : 0 < radius σ z := Real.sqrt_pos.mpr hz.2
    rw [inside hs hp hx hz.1 hr hb (hg z hx),norm_mul]
    exact mul_le_mul_of_nonneg_right (hT (pull σ b z) ⟨hb,hx,on_circle hr⟩ q ⟨hp.le,le_of_lt hq'⟩)
      (norm_nonneg _)
  · obtain ⟨h₁,h₂⟩ := outside h hb hz.1 hx hu k w N
    rw [h₁,h₂,sub_zero,norm_zero]
    positivity

theorem undo (hH : ContDiff ℝ ∞ H) (hu : 0 < center σ q b.1 b.2)
    (hi : Integrable (moved H σ k w b q) halfPlane) :
    Integrable (raw H σ k w q b) halfPlane ∧
    (∫ z, raw H σ k w q b z ∂halfPlane) = ∫ z, moved H σ k w b q z ∂halfPlane := by
  let u := center σ q b.1 b.2
  have hn : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have h' : Integrable (fun z : Z => raw H σ k w q b (u*z.1,z.2)) halfPlane := by
    refine (hi.const_mul (u:ℂ)⁻¹).congr (Eventually.of_forall fun z => ?_)
    exact inv_mul_cancel_left₀ hn _
  obtain ⟨hi',he⟩ := ConeMajorant.unscale hu (measurable_raw hH σ k w b q) h'
  refine ⟨hi',?_⟩
  rw [he,Complex.real_smul,← integral_const_mul]
  rfl

/-- The error estimate controls the L¹ norm before forming the integral.
The polynomial coefficients integrate Taylor jets of the smooth factor
against the stationary kernel. -/
theorem expansion (hH : ContDiff ℝ ∞ H) (h : Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params,
      Integrable (raw H σ k w q b) halfPlane ∧
      Integrable (fun z => moved H σ k w b q z - poly H σ k w b N q z) halfPlane ∧
      (∫ z, ‖moved H σ k w b q z - poly H σ k w b N q z‖ ∂halfPlane) ≤ C*q^N ∧
      ‖(∫ z, raw H σ k w q b z ∂halfPlane) -
        ∑ j ∈ Finset.range N, (q:ℂ)^j * coefficient H σ k w b j‖ ≤ C*q^N := by
  obtain ⟨M,hM,hb⟩ := pointwise hH h hs k w N
  have hi := fixed_integrable hs hk hw ht
  let C := M * ∫ z, ‖fixed σ k w z‖ ∂halfPlane
  refine ⟨C,mul_nonneg hM (integral_nonneg fun _ => norm_nonneg _),?_⟩
  filter_upwards [hb] with q hq
  intro b hb
  obtain ⟨hu,hle⟩ := hq b hb
  obtain ⟨hp,he⟩ := polynomial hH (hi.indicator compact_region.measurableSet) b N q
  let f := fun z => moved H σ k w b q z - poly H σ k w b N q z
  have hg := hi.norm.const_mul (M*q^N)
  have hf : Integrable f halfPlane :=
    hg.mono' ((measurable_moved hH σ k w b q).aestronglyMeasurable.sub hp.aestronglyMeasurable) hle
  have h₁ : (∫ z, ‖f z‖ ∂halfPlane) ≤ C*q^N := by
    refine (integral_mono_ae hf.norm hg hle).trans_eq ?_
    rw [integral_const_mul]
    unfold C
    ring
  have hm : Integrable (moved H σ k w b q) halfPlane :=
    (hf.add hp).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  obtain ⟨hr,hr'⟩ := undo hH hu hm
  refine ⟨hr,hf,h₁,?_⟩
  rw [hr',← he,← integral_sub hm hp]
  exact (norm_integral_le_integral_norm f).trans h₁

/-- Both faces have the same normalized transverse scale 6, with the
respective sign. The support may be any of the allowed smooth cutoffs. -/
theorem face (h : Supported H) (hb : b ∈ params) (hf : b.1=0 ∨ b.2=0)
    (σ : ℝ) (k w : ℂ) :
    coefficient H σ k w b 0 =
      ∫ z, H (0,b,z) * scaledKernel k w 6 (fun x => 1 + σ*x) z ∂halfPlane := by
  rw [coefficient,Nat.factorial_zero,Nat.cast_one,div_one]
  apply integral_congr_ae
  filter_upwards [ConeMajorant.almost σ] with z hz
  have hr : 0 < radius σ z := Real.sqrt_pos.mpr hz.2
  by_cases hx : z ∈ region
  · have hp : pull σ b z ∈ box := ⟨hb,hx,on_circle hr⟩
    have he : (z.2^2+(1+σ*z.1)^2) * Q σ (0,pull σ b z) =
        z.2^2+(6*(1+σ*z.1))^2 := by
      rw [← radius_sq,q_zero]
      simp only [pull,dir]
      rcases hf with hf | hf <;> rw [hf] <;> field_simp <;> ring
    have hq : 0 ≤ Q σ (0,pull σ b z) := (q_pos σ _ hp.2.2).le
    simp only [term,indicator_of_mem hp,jet,Function.iterate_zero_apply,lift,center_zero,
      Complex.ofReal_one,Complex.one_cpow,one_mul,fixed,scaledKernel,fibre,← he,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hz.2.le hq]
    change (Q σ (0,pull σ b z) : ℂ)^k * H (0,b,z) * _ =
      H (0,b,z) * _
    ring
  · have hp : pull σ b z ∉ box := fun h => hx h.2.1
    have hh : H (0,b,z) = 0 := by
      by_contra hn
      have hd := (h 0 b hb z hz.1.le hn).2
      exact hx ⟨⟨hz.1.le,by nlinarith [sq_nonneg z.2]⟩,
        by nlinarith [sq_nonneg z.1],by nlinarith [sq_nonneg z.1]⟩
    simp [term,hh,indicator_of_notMem hp]

end Cue.InnerExpansion
