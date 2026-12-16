import Cue.InnerUniform

/-!
# Holomorphy along arbitrary analytic parameter curves

The same integrable majorant works simultaneously along a whole curve
in the exponent pair (k,w). In particular one can vary either exponent
while the other is held fixed. The null set is independent of the exponents.
-/

noncomputable section
namespace Cue.InnerHolomorphic

open InnerParameters InnerExpansion InnerFactor InnerMajorant InnerCenter MeasureTheory Set Filter Mellin
open scoped Topology ContDiff

variable {σ : ℝ} {K : Set Param} {H : Weight}

set_option maxHeartbeats 800000 in
/-- Pass from individual almost everywhere bounds to a common null set. -/
theorem simultaneous (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain) :
    ∃ g : Z → ℝ, Integrable g halfPlane ∧ (∀ z, 0 ≤ g z) ∧
      ∀ᵐ z ∂halfPlane, z ∈ region → ∀ p ∈ K, ‖fixed σ p.1 p.2 z‖ ≤ g z := by
  obtain ⟨g,hg,hg₀,hb⟩ := InnerMajorant.bound hs hK hd
  obtain ⟨S,hS,hD⟩ := TopologicalSpace.exists_countable_dense K
  letI : Countable S := hS.to_subtype
  have h₁ : ∀ᵐ z ∂halfPlane, ∀ p : S, z ∈ region →
      ‖fixed σ p.val.val.1 p.val.val.2 z‖ ≤ g z := ae_all_iff.mpr fun p => hb _ p.val.property
  refine ⟨g,hg,hg₀,?_⟩
  filter_upwards [h₁,ConeMajorant.almost σ] with z hb' hz
  intro hx p hp
  have hc : Continuous (fun p : K => fixed σ p.val.1 p.val.2 z) := by
    simp only [fixed,scaledKernel,fibre,one_mul]
    exact ((continuous_subtype_val.snd.sub continuous_const).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr hz.1.ne'))).mul
        (continuous_subtype_val.fst.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hz.2.ne')))
  have hh : S ⊆ {p : K | ‖fixed σ p.val.1 p.val.2 z‖ ≤ g z} :=
    fun s hs' => hb' ⟨s,hs'⟩ hx
  have hi := closure_minimal hh (isClosed_le hc.norm continuous_const)
  exact hi (hD (⟨p,hp⟩ : K))

theorem dominate (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p))
    (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain) :
    ∃ G : Z → ℝ, Integrable G halfPlane ∧
      ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, 0 < center σ q b.1 b.2 ∧
        ∀ᵐ z ∂halfPlane, ∀ p ∈ K, ‖moved (envelope H p) σ p.1 p.2 b q z‖ ≤ G z := by
  obtain ⟨δ,M,hδ,hM,hT⟩ := InnerParameters.uniform hH σ hK 0
  obtain ⟨ε,hε,he⟩ := regular σ
  obtain ⟨g,hg,hg₀,hb⟩ := simultaneous hs hK hd
  refine ⟨fun z => g z * M,hg.mul_const M,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with q hq hq' hq''
  intro b hB
  have hpos : 0 < q := hq
  have hreg := fun z hz => he b hB z hz q ⟨hpos.le,le_of_lt hq''⟩
  have hu : 1/2 < center σ q b.1 b.2 := (hreg (0,0) (by norm_num [region])).1
  refine ⟨lt_trans (by norm_num) hu,?_⟩
  filter_upwards [ConeMajorant.almost σ,hb] with z hz hbg
  intro p hp
  by_cases hx : z ∈ region
  · have hr : 0 < radius σ z := Real.sqrt_pos.mpr hz.2
    have hl : ‖lift (envelope H p) σ p.1 p.2 (q,pull σ b z)‖ ≤ M := by
      simpa [MixedTaylor.T] using hT p hp (pull σ b z) ⟨hB,hx,on_circle hr⟩ q ⟨hpos.le,le_of_lt hq'⟩
    have hf : moved (envelope H p) σ p.1 p.2 b q z =
        fixed σ p.1 p.2 z * lift (envelope H p) σ p.1 p.2 (q,pull σ b z) :=
      factor hs hpos (hreg z hx) hz.1 hr _ _ _
    rw [hf,norm_mul]
    exact mul_le_mul (hbg hx p hp) hl (norm_nonneg _) (hg₀ z)
  rw [(outside (h p hp) hB hz.1 hx hu p.1 p.2 0).1,norm_zero]
  exact mul_nonneg (hg₀ z) hM

def value (H : Weight) (σ q : ℝ) (b : Z) (p : Param) :=
  ∫ z, raw (envelope H p) σ p.1 p.2 q b z ∂halfPlane

variable {V : Set ℂ} {P : ℂ → Param}

theorem analytic (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p))
    (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    (ha : ∀ x, DifferentiableOn ℂ (fun w => H (P w,x)) V) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, AnalyticOnNhd ℂ (fun w => value H σ q b (P w)) V := by
  obtain ⟨G,hG,hh⟩ := dominate hH h hs hK hd
  filter_upwards [hh] with q hq
  intro b hB
  obtain ⟨hu,hb⟩ := hq b hB
  let F := fun w => moved (envelope H (P w)) σ (P w).1 (P w).2 b q
  have hm (w : ℂ) : AEStronglyMeasurable (F w) halfPlane :=
    (measurable_moved (smooth_envelope hH (P w)) σ (P w).1 (P w).2 b q).aestronglyMeasurable
  have he : ∀ᵐ z ∂halfPlane, ∀ w ∈ V, ‖F w z‖ ≤ G z := by
    filter_upwards [hb] with z hz
    exact fun w hw => hz (P w) (hi hw)
  have ht : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have ht' : ∀ᵐ z : Z ∂halfPlane, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae ht
  have hf : ∀ᵐ z ∂halfPlane, DifferentiableOn ℂ (fun w => F w z) V := by
    filter_upwards [ConeMajorant.almost σ,ht'] with z hz ht₀
    let u := center σ q b.1 b.2
    have hn : ConeInner.model σ b.1 b.2 q (u*z.1) z.2 ≠ 0 :=
      fun hh' => ht₀ (congrArg Complex.re hh')
    have hy := Complex.ofReal_ne_zero.mpr (mul_pos hu hz.1).ne'
    have hn' := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
    exact ((((hp.snd.sub (differentiableOn_const 1)).const_cpow (.inl hy)).mul
      (hp.fst.const_cpow (.inl hn'))).mul (ha (q,b,u*z.1,z.2))).const_mul (u:ℂ)
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (Outer.analytic_integral ho hm hG hf he).differentiableOn.congr
  intro w hw
  have hfi : Integrable (F w) halfPlane := hG.mono' (hm w) (he.mono (fun _ h' => h' w hw))
  exact (undo (smooth_envelope hH (P w)) hu hfi).2

end Cue.InnerHolomorphic
