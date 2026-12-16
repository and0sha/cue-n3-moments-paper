import Cue.IContCorner
import Cue.ResidueOuter

/-! # Local remainder terms for the inner side of the cone

After the Taylor subtraction, the two remaining variables may be
integrated on the whole small corner, including arbitrarily close to
either face. Each such remainder is an admissible local term in the
residue argument, with at most simple poles on the Taylor lattice.
-/
noncomputable section
namespace Cue.IContResult

open IContActual IContExpansion IContClear IContControl IContCorner IContIntegral InnerFactor
open Set Filter MeasureTheory ResidueTerms Endpoint
open scoped Topology ContDiff

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k p : ℂ} {g : Jets}

/-- The local representative with the rising factorial removed has at
most simple poles, including when the original coefficient vanishes. -/
theorem simple {T : ℂ → ℂ} (h : AnalyticAt ℂ T p) (m : ℕ) :
    ∃ c, HasResidue (fun w => (rise m w)⁻¹ * T w) p c := by
  by_cases hn : rise m p ≠ 0
  · exact ⟨0,zero_residue ((((diff m).analyticAt p).inv hn).mul h)⟩
  have hzero : ∃ j ∈ Finset.range m, p + (j:ℂ) = 0 := by
    by_contra! h'
    exact hn (Finset.prod_ne_zero_iff.mpr h')
  obtain ⟨j,hj,he⟩ := hzero
  let P := fun w : ℂ => ∏ i ∈ (Finset.range m).erase j, (w+i)
  have ha : AnalyticAt ℂ P p :=
    (show Differentiable ℂ P by unfold P; fun_prop).analyticAt _
  have hp : P p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi h'
    exact (Finset.mem_erase.mp hi).1 (Nat.cast_injective (R := ℂ)
      (add_left_cancel (h'.trans he.symm)))
  refine ⟨_,_,(ha.inv hp).mul h,rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hr : rise m w = (w-p) * P w := by
    rw [rise,← Finset.mul_prod_erase _ (fun i : ℕ => w+i) hj,
      eq_neg_of_add_eq_zero_left he,sub_neg_eq_add]
  change (P w)⁻¹ * T w = _
  rw [hr,mul_inv]
  have hw' : w-p ≠ 0 := sub_ne_zero.mpr hw
  field_simp

def Result (H : Envelope) (σ : ℝ) (k : ℂ) (g : Jets) (K : Set ℂ) (N : ℕ) (L : ℝ) :=
  ∀ p ∈ K,
    ResidueOuter.Local k p (remainder H σ k g N L) ∧
    (∀ᶠ w in 𝓝[≠] p, IntegrableOn (integrand H σ k g N w) (Outer.corner L)) ∧
    (∃ c, HasResidue (remainder H σ k g N L) p c) ∧
    (IContExpansion.regular p →
      IntegrableOn (integrand H σ k g N p) (Outer.corner L) ∧
      AnalyticAt ℂ (remainder H σ k g N L) p)

theorem on_open (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : extendsJets H σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K)
    (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m)
    (n : ℕ) (hd : ∀ w ∈ K, 0 ≤ (Cone.d w k).re + n)
    (hr : ∀ w ∈ K, 0 ≤ (Cone.radial w k).re + n) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, Result H σ k g V (n+n) L := by
  filter_upwards [integrate hH h hs hk hK ho hi m hp n hd hr,
    uncancel hH h hs hk hg m (n+n)] with L hL hL'
  intro p hv
  let T := cleared H σ k m (n+n) L
  have ha : AnalyticAt ℂ T p := hL.2 p hv
  have he : ∀ᶠ w in 𝓝[≠] p, IntegrableOn (integrand H σ k g (n+n) w) (Outer.corner L) ∧
      (rise m w)⁻¹ * T w = remainder H σ k g (n+n) L w := by
    filter_upwards [punctured p,eventually_nhdsWithin_of_eventually_nhds
      (ho.mem_nhds hv)] with w hw hw'
    exact hL' w (hp w (hi hw')) hw (hL.1 w (hi hw'))
  have heq : (fun w => (rise m w)⁻¹ * T w) =ᶠ[𝓝[≠] p] remainder H σ k g (n+n) L :=
    he.mono fun _ hw => hw.2
  obtain ⟨c,hc⟩ := simple ha m
  refine ⟨.congr (.term ((piece_inv k p m).mul (.hol ha))) heq,
    he.mono (fun _ hw => hw.1),⟨c,Connection.congr_residue hc heq⟩,?_⟩
  intro hreg
  refine ⟨(hL' p (hp p (hi hv)) hreg (hL.1 p (hi hv))).1,?_⟩
  apply ((((diff m).analyticAt p).inv (nonzero m hreg)).mul ha).congr
  have hdom : p ∈ IContDomain.domain m := ⟨by linarith [hp p (hi hv)],hreg⟩
  filter_upwards [ho.mem_nhds hv,(IContDomain.isOpen_domain m).mem_nhds hdom] with w hw hw'
  exact (hL' w (hp w (hi hw)) hw'.2 (hL.1 w (hi hw))).2

theorem compact (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : extendsJets H σ k g)
    (hK : IsCompact K) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, Result H σ k g K N L := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id' K)
  obtain ⟨m,hm⟩ := exists_nat_gt (B+1)
  let U := Metric.ball (0:ℂ) (B+1)
  let S := Metric.closedBall (0:ℂ) (B+1)
  have hsub : K ⊆ U := by
    intro w hw
    rw [Metric.mem_ball,dist_zero_right]
    exact (hB w hw).trans_lt (lt_add_one _)
  have hp : ∀ w ∈ S, 0 < w.re + m := by
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    linarith [Complex.abs_re_le_norm w,neg_le_abs w.re]
  let n := m + N₀ + 1
  have hn : (m:ℝ) + 1 ≤ n := by unfold n; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hd : ∀ w ∈ S, 0 ≤ (Cone.d w k).re + n := by
    intro w hw
    norm_num [Cone.d]
    linarith [hp w hw]
  have hr : ∀ w ∈ S, 0 ≤ (Cone.radial w k).re + n := by
    intro w hw
    norm_num [Cone.radial]
    linarith [hp w hw]
  refine ⟨n+n,by unfold n; omega,?_⟩
  filter_upwards [on_open hH h hs hk hg (isCompact_closedBall _ _) Metric.isOpen_ball
    Metric.ball_subset_closedBall m hp n hd hr] with L hL
  exact fun p hw => hL p (hsub hw)


/-- The integrated remainder makes no contribution to any of the three
leading residues when the exponents are nonresonant. -/
theorem Result.zero {N : ℕ} {L : ℝ}
    (h : Result H σ k g K N L) (hp : p ∈ K) (hk : Cone.Nonresonant k)
    (hf : Face k p) : HasResidue (remainder H σ k g N L) p 0 := by
  have hr : IContExpansion.regular p :=
    fun j => (Den.taylor (k := k) j).nonzero hk hf
  exact zero_residue (((h p hp).2.2.2 hr).2)

/-- The radial cutoff kernel with no assumed Mellin continuation,
Taylor estimates, or integrated remainder estimates. The same jets
work in every fixed compact set, for arbitrarily high target orders. -/
theorem moving (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) :
    ∃ g : Jets,
      (∀ j b, b ∈ params → IContSplit.Extends
        (fun w => InnerAnalytic.coeff InnerCutoff.bare σ b j (k,w)) (g j b)) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, IContExpansion.regular w) →
        Uniform K (IContGlobal.inner σ k) g) ∧
      ∀ K : Set ℂ, IsCompact K → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
        ∀ᶠ L : ℝ in 𝓝[>] 0,
          Result (InnerParameters.envelope InnerCutoff.bare (k,1)) σ k g K N L := by
  obtain ⟨g,hg,hU⟩ := (IContGlobal.moving hs hk).2
  refine ⟨g,hg,hU,?_⟩
  have hH := InnerParameters.smooth_envelope InnerCutoff.smooth_bare (k,1)
  have h : InnerExpansion.Supported (InnerParameters.envelope InnerCutoff.bare (k,1)) :=
    InnerCutoff.support (fun _ => 1) (k,1)
  have he (w : ℂ) : InnerParameters.envelope InnerCutoff.bare (k,w) =
      InnerParameters.envelope InnerCutoff.bare (k,1) := rfl
  have he' : extendsJets (InnerParameters.envelope InnerCutoff.bare (k,1)) σ k g := by
    intro j b hb
    simpa only [InnerAnalytic.coeff,he] using hg j b hb
  exact fun _ hK N₀ => compact hH h hs hk he' hK N₀

end Cue.IContResult
