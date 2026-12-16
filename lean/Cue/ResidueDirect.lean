import Cue.ResidueContinuation

/-!
# Convergence from the nonzero radial residue

The chart identity uses the totalized Mellin integral. We derive
ordinary convergence on a neighborhood of its center. A nonzero
residue prevents vanishing of the continued expression as a germ.
Convergence on a punctured disk then fills in vertically.
-/
noncomputable section
namespace Cue.ResidueDirect

open Complex Set Filter MeasureTheory Cone Endpoint Connection Mellin
open ResidueWindow ResiduePhysical ResidueNormalized ResidueParameter
open ResidueContinuation
open scoped Topology Real

variable {z w k A : ℂ} {f χ ψ : ℝ → ℂ} {i : Bool} {b : ℝ}

/-- Absolute convergence depends only on the real part. -/
theorem vertical (hf : MellinConvergent f w) (hw : z.re = w.re) :
    MellinConvergent f z := by
  have hm : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (z-w))
      (volume.restrict (Ioi 0)) :=
    (measurable_ofReal.pow measurable_const).aestronglyMeasurable
  have ha : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ‖(t:ℂ) ^ (z-w)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht, sub_re, hw, sub_self, Real.rpow_zero]
  have hi := Integrable.bdd_mul hf hm ha
  refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt ht)),
    show z-w+(w-1) = z-1 by ring]

theorem near_vertical {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P w) :
    ∃ w : ℂ, w.re = z.re ∧ w ≠ z ∧ P w := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨z + ((ε/2 : ℝ):ℂ)*I, by simp, ?_, hp ?_⟩
  · have hp : ε/2 ≠ 0 := (half_pos hε).ne'
    simpa using hp
  · rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,
      Complex.norm_of_nonneg (half_pos hε).le]
    linarith

/-- A nonzero punctured germ of ordinary integral values suffices. -/
theorem center (h : ∀ᶠ w in 𝓝[≠] z, mellin f w ≠ 0) :
    ∀ᶠ w in 𝓝 z, MellinConvergent f w := by
  have hp : ∀ᶠ w in 𝓝 z, w ≠ z → MellinConvergent f w := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw
    intro hn
    by_contra hi
    exact hw hn (integral_undef hi)
  obtain ⟨_,he,hn,hi⟩ := near_vertical hp
  filter_upwards [hp] with w hw
  by_cases h' : w = z
  · exact vertical (hi hn) (h' ▸ he.symm)
  exact hw h'

theorem radial_nonzero (hk : Nonresonant k) (i : Bool) : radialValue i k ≠ 0 := by
  have hn := Faces.nonzero hk (w₃ k) (.inr rfl)
  refine mul_ne_zero (radialFactor_ne hk) ?_
  cases i
  · exact hn.1
  · exact hn.2

theorem radial_residue (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (h : Charts (profiles k A ψ) k i χ b) :
    HasResidue (continuation h) (w₃ k) (radialValue i k) := by
  rw [radialValue,← Models.radial_eq]
  convert (chart_residues h hk.1 hb hk.2).2.1 using 1
  simp only [Strip.scaled,profiles,Models.radial,Models.continued]
  ring

/-- The radial pole rules out a vanishing Mellin germ in the strip.
This argument does not require evaluating the angular cutoff integral. -/
theorem nonzero (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (h : Charts (profiles k A ψ) k i χ b) :
    ∀ᶠ w in 𝓝[≠] h.z, mellin (physical i χ k) w ≠ 0 := by
  have hb' := (faces_mem hk.1 hb).1
  have hz := ResidueAvoid.strip hk.1 hb' h.lower h.upper
  have h₃ := (ResidueAvoid.faces hk.1 hb hk.2).2.1
  have hm := ResiduePhysical.meromorphic h
  have hn : ∀ᶠ w in 𝓝[≠] h.z, continuation h w ≠ 0 := by
    refine (hm _ hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro he
    obtain ⟨y,hy,hn,ho⟩ := near_vertical
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he))
    have heq : continuation h =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [eventually_ne_nhds hn, ho] with w hw hh
      exact hh hw
    have hy' := ResidueAvoid.strip (z := y) hk.1 hb' (hy.symm ▸ h.lower) (hy.symm ▸ h.upper)
    have hzero := continue_on (ResidueAvoid.connected hk.1 hb' h.lower h.upper)
      hm (fun x _ => (Meromorphic.const 0) x) hy' heq h₃
    exact radial_nonzero hk.2 i ((congr_residue (radial_residue hk hb h) hzero).unique
      (zero_residue analyticAt_const))
  filter_upwards [hn,(agreement h hk.1).filter_mono nhdsWithin_le_nhds] with w hw he
  exact he.symm ▸ hw

theorem converges (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (h : Charts (profiles k A ψ) k i χ b) :
    ∀ᶠ w in 𝓝 h.z, MellinConvergent (physical i χ k) w :=
  center (nonzero hk hb h)

theorem direct (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re) (h : Charts (profiles k A ψ) k i χ b) :
    ∃ G, Physical i χ k b h.z G A (radialValue i k) (pairValue i k) ∧
      ∀ F : ℂ → ℂ, MeromorphicOn F (ResidueAvoid.window k b) →
        mellin (physical i χ k) =ᶠ[𝓝 h.z] F →
        ∀ p ∈ ResidueAvoid.window k b, G =ᶠ[𝓝[≠] p] F :=
  ResidueContinuation.direct hk hc hs hb h (converges hk hb h)

/-- Comparison of the two physical Mellin transforms from the chart
identities alone. Neither convergence nor a Frobenius jet is assumed. -/
theorem direct_ratios (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re)
    (l : Charts (profiles k A ψ) k true χ b) (r : Charts (profiles k A ψ) k false χ b) :
    ∃ G H a c d e,
      Physical true χ k b l.z G A a c ∧ Physical false χ k b r.z H A d e ∧
      d ≠ 0 ∧ e ≠ 0 ∧ a / d = 2 * cos (π * k) ∧ c / e = -cot (π * k) :=
  ResidueContinuation.direct_ratios hk hc hs hb l r (converges hk hb l) (converges hk hb r)

/-- Any continuation agreeing with the physical integral near the
same point has these residues, not only the one we constructed. -/
theorem identify {G : ℂ → ℂ} {a₄ a₃ a₂ : ℂ} (hk : k ∈ domain)
    (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re) (h : Charts (profiles k A ψ) k i χ b)
    (hg : Physical i χ k b h.z G a₄ a₃ a₂) :
    a₄ = A ∧ a₃ = radialValue i k ∧ a₂ = pairValue i k := by
  obtain ⟨_,⟨_,_,h₄,h₃,h₂⟩,hu⟩ := direct hk hc hs hb h
  obtain ⟨hm,ho,g₄,g₃,g₂⟩ := hg
  have he := hu G hm (ho.mono fun _ he => he.2)
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk.1 hb hk.2
  exact ⟨g₄.unique (congr_residue h₄ (he _ p₄)),g₃.unique (congr_residue h₃ (he _ p₃)),
    g₂.unique (congr_residue h₂ (he _ p₂))⟩

/-- The two ratios computed from any admissible physical Mellin
continuations. Both signs use the same cutoff and normalization. -/
def RatiosAt (k u v : ℂ) : Prop :=
  k ∈ domain ∧
  ∃ (A : ℂ) (χ ψ : ℝ → ℂ) (b : ℝ), Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧ b < (w₄ k).re ∧
    ∃ (l : Charts (profiles k A ψ) k true χ b) (r : Charts (profiles k A ψ) k false χ b)
      (G H : ℂ → ℂ) (a₄ a₃ a₂ c₄ c₃ c₂ : ℂ),
      Physical true χ k b l.z G a₄ a₃ a₂ ∧ Physical false χ k b r.z H c₄ c₃ c₂ ∧
      u = a₃ / c₃ ∧ v = a₂ / c₂

theorem realize (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re)
    (l : Charts (profiles k A ψ) k true χ b) (r : Charts (profiles k A ψ) k false χ b) :
    ∃ u v : ℂ, RatiosAt k u v := by
  obtain ⟨G,H,a,c,d,e,hG,hH,_⟩ := direct_ratios hk hc hs hb l r
  exact ⟨_,_,hk,A,χ,ψ,b,hc,hs,hb,l,r,G,H,A,a,c,A,d,e,hG,hH,rfl,rfl⟩

theorem RatiosAt.values {u v : ℂ} (h : RatiosAt k u v) :
    u = 2 * cos (π * k) ∧ v = -cot (π * k) := by
  obtain ⟨hk,_,_,_,_,hc,hs,hb,l,r,_,_,_,_,_,_,_,_,hG,hH,rfl,rfl⟩ := h
  obtain ⟨_,h₃,h₂⟩ := identify hk hc hs hb l hG
  obtain ⟨_,g₃,g₂⟩ := identify hk hc hs hb r hH
  rw [h₃,h₂,g₃,g₂]
  exact (gammaRatios hk.2).2.2

/-- The meromorphic continuations in k of the scaled physical residue
ratios are unique on the entire complex plane, even at resonances.
No analytic dependence on k of the input functions or charts is used. -/
theorem global_ratios {S : Set ℂ} {u v : ℂ → ℂ}
    (hs : ∃ᶠ k in 𝓝[≠] z, k ∈ S) (h : ∀ k ∈ S, RatiosAt k (u k) (v k)) :
    Extends S z u (fun k => 2 * cos (π * k)) ∧
    Extends S z v (fun k => -cot (π * k)) :=
  ⟨ResidueContinuation.extend hs cosine (fun k hk => (h k hk).values.1),
    ResidueContinuation.extend hs cotangent (fun k hk => (h k hk).values.2)⟩

end Cue.ResidueDirect
