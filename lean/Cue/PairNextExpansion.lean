import Cue.PairNextMoment

/-! # Uniform expansion of the singular part of the actual pair integral

The cutoff is fixed in the scaled coordinates and may depend smoothly
on the gap q and on the third angle. The minus-side zero moves in both
transverse directions. Changing to the exact normalized derivative makes
the singular factor independent of q throughout the Taylor subtraction.
-/
noncomputable section
namespace Cue.PairNextExpansion

open Filter Set Metric MeasureTheory PairChart PairNextChart PairNextJac
open PairNextMoment PairNextTaylor
open scoped Topology ContDiff

variable {γ : ℝ} {k : ℂ} {K : Set ℂ}

theorem box {U : Param → Prop} (h : ∀ᶠ a in 𝓝 (γ,0), U a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ closedBall γ ε, ∀ q ∈ Icc 0 ε, U (α,q) := by
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨ε,hε,fun α hα q hq => hb ?_⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff]
  exact ⟨hα,by simpa [Real.dist_eq, abs_of_nonneg hq.1] using hq.2⟩

def kernel (k w : ℂ) (χ : Domain → ℂ) (α q : ℝ) :=
  integrand (H k w χ) k (α,q)

/-- For all Re k > -1, all Mellin parameters on a compact set,
and every order N, the error is bounded uniformly in w and α.
The finite sum is a Taylor polynomial in q with coefficients given
by integrals of the explicit inverse-coordinate jets. -/
theorem expansion_all (hγ : (1:ℂ) ≠ unit γ) :
    ∃ (g : Domain → ℂ) (R r ε : ℝ), Chart γ g R ∧ 0 < r ∧ 0 < ε ∧
      ∀ χ : Domain → ℂ, ContDiff ℝ ∞ χ → (∀ p, χ p ≠ 0 → ‖p.2‖ ≤ r) →
      ∀ k : ℂ, -1 < k.re → ∀ K : Set ℂ, IsCompact K → ∀ N : ℕ, ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ α ∈ closedBall γ ε, ∀ w ∈ K,
        (∀ j : ℕ, IntegrableOn
          (fun z => jet (F g k χ) j (α,w) z * PairNextJac.pow k z) (closedBall 0 R)) ∧
        ∀ q ∈ Icc 0 δ, Integrable (kernel k w χ α q) ∧
          ‖(∫ x, kernel k w χ α q x) - approx (F g k χ) k R (α,w) N q‖ ≤ M*q^N := by
  obtain ⟨g,R,hc⟩ := exists_chart hγ
  obtain ⟨r,hr,hi⟩ := image_contains hc hγ hc.radius
  have hs : ∀ᶠ a : Param in 𝓝 (γ,0), (1:ℂ) ≠ unit a.1 := by
    have hu : ContinuousAt (fun a : Param => unit a.1) (γ,0) :=
      (unit_joint contDiffAt_fst).continuousAt
    exact (hu.eventually_ne hγ.symm).mono fun _ h => h.symm
  obtain ⟨ε,hε,hbox⟩ := box (hc.regular.and (hi.and ((change hc).and hs)))
  refine ⟨g,R,r,ε,hc,hr,hε,?_⟩
  intro χ hχ hcut k hk K hK N
  let J := closedBall γ ε ×ˢ K
  have hJ : IsCompact J := (isCompact_closedBall _ _).prod hK
  have hsmooth : ∀ p ∈ J, ∀ z ∈ closedBall (0:ℂ) R,
      ContDiffAt ℝ ∞ (F g k χ) (0,p,z) := by
    rintro ⟨α,w⟩ hα z hz
    obtain ⟨h₁,_,_,h₂⟩ := hbox α hα.1 0 (left_mem_Icc.mpr hε.le)
    obtain ⟨hg,he,hn,_⟩ := h₁ z hz
    rw [PairNextChart.start h₂] at he
    have hz' : ‖z‖ < 1/2 := he ▸ hn
    exact smooth_F hg he hz' h₂ hχ k
  obtain ⟨δ,M,hδ,hM,hb⟩ := uniform hJ hc.radius hk hsmooth N
  refine ⟨min δ ε,M,lt_min hδ hε,hM,fun α hα w hw => ?_⟩
  obtain ⟨hj,ht⟩ := hb (α,w) ⟨hα,hw⟩
  refine ⟨hj,fun q hq => ?_⟩
  obtain ⟨hint,hbound⟩ := ht q ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  obtain ⟨_,hin,he,_⟩ := hbox α hα q ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  let S := closedBall (0:ℂ) R
  let T := slice g (α,q) '' S
  have hz (x : ℂ) (h : x ∉ T) : kernel k w χ α q x = 0 := by
    have hχ₀ : χ ((α,q),x) = 0 := by
      by_contra hx
      apply h
      exact hin (by simpa [mem_closedBall] using hcut ((α,q),x) hx)
    simp only [kernel,integrand,H,hχ₀,zero_mul]
  obtain ⟨hi',he'⟩ := he (H k w χ) k S (Set.Subset.rfl) measurableSet_closedBall
  have hi'' : IntegrableOn (kernel k w χ α q) T := hi'.mpr hint
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (show Function.support (kernel k w χ α q) ⊆ T from
      fun x h => by_contra fun hn => h (hz x hn))).mp hi'',?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (congrArg (fun c => ‖c - approx (F g k χ) k R (α,w) N q‖) he').trans_le hbound


theorem expansion (hγ : (1:ℂ) ≠ unit γ) (hk : -1 < k.re) (hK : IsCompact K) :
    ∃ (g : Domain → ℂ) (R r ε : ℝ), Chart γ g R ∧ 0 < r ∧ 0 < ε ∧
      ∀ χ : Domain → ℂ, ContDiff ℝ ∞ χ → (∀ p, χ p ≠ 0 → ‖p.2‖ ≤ r) →
      ∀ N : ℕ, ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ α ∈ closedBall γ ε, ∀ w ∈ K,
        (∀ j : ℕ, IntegrableOn
          (fun z => jet (F g k χ) j (α,w) z * PairNextJac.pow k z) (closedBall 0 R)) ∧
        ∀ q ∈ Icc 0 δ, Integrable (kernel k w χ α q) ∧
          ‖(∫ x, kernel k w χ α q x) - approx (F g k χ) k R (α,w) N q‖ ≤ M*q^N := by
  obtain ⟨g,R,r,ε,hc,hr,hε,ha⟩ := expansion_all hγ
  exact ⟨g,R,r,ε,hc,hr,hε,fun χ hχ hs => ha χ hχ hs k hk K hK⟩

end Cue.PairNextExpansion
