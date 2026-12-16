import Cue.IContDomain
import Cue.IContDecomp
import Cue.InnerAnalytic

/-! # Identification of the coefficients after endpoint subtraction

The shifted integral gives an explicit expansion on each regular half-plane.
At positive real part its coefficients are determined by asymptotic
uniqueness. Holomorphic uniqueness identifies them on the entire half-plane
with the meromorphic continuations of the original recentered jets.
-/
noncomputable section
namespace Cue.IContIdentify

open IContSplit IContActual IContExpansion IContDecomp IContDomain InnerFactor
open Set Filter Mellin
open scoped Topology ContDiff

variable {H : Envelope} {σ : ℝ} {k w : ℂ} {b : Z}

theorem unique {f g : ℝ → Z → ℂ → ℂ} {A B : ℕ → Z → ℂ → ℂ}
    (hb : b ∈ params) (hf : Uniform {w} f A) (hg : Uniform {w} g B)
    (he : ∀ᶠ q in 𝓝[>] (0:ℝ), f q b w = g q b w)
    (j : ℕ) : A j b w = B j b w := by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    obtain ⟨C,hC,hf'⟩ := hf (n+1)
    obtain ⟨D,hD,hg'⟩ := hg (n+1)
    have hp : 0 < ‖A n b w - B n b w‖/(C+D+1) := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      positivity
    obtain ⟨q,⟨⟨⟨hfq,hgq⟩,heq⟩,hq⟩,hq'⟩ := ((((hf'.and hg').and he).and
      (show ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q from self_mem_nhdsWithin)).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp))).exists
    have hfq' := hfq b hb w rfl
    have hgq' := hgq b hb w rfl
    have hsum : (∑ j ∈ Finset.range n, (q:ℂ)^j * A j b w) =
        (∑ j ∈ Finset.range n, (q:ℂ)^j * B j b w) :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ,hsum,heq] at hfq'
    rw [Finset.sum_range_succ] at hgq'
    have he' : ‖(q:ℂ)^n * (A n b w - B n b w)‖ ≤ D*q^(n+1) + C*q^(n+1) := by
      refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add hgq' hfq'))
      congr 1
      ring
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le] at he'
    have he'' : ‖A n b w - B n b w‖ ≤ (C+D)*q := by
      apply le_of_mul_le_mul_left _ (show 0 < q^n by positivity)
      exact he'.trans (le_of_eq (by ring))
    have h' := (lt_div_iff₀ (by positivity : 0 < C+D+1)).mp hq'
    linarith

theorem analytic (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hb : b ∈ params)
    (m j : ℕ) : AnalyticOnNhd ℂ (expansion H σ k m j b) (domain m) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_domain m).mem_nhds hz)
  refine DifferentiableOn.analyticAt (s := Metric.ball z r) ?_ (Metric.ball_mem_nhds z hr)
  apply InnerAnalytic.extract Metric.isOpen_ball (f := fun q => ac H σ k q b)
    (c := fun j => expansion H σ k m j b)
  · filter_upwards [actual hH h hs hk] with q hq
    intro w hw
    exact ((hq b hb).2.1.2.1 w (hr' (Metric.ball_subset_closedBall hw)).2).differentiableAt.differentiableWithinAt
  intro N
  obtain ⟨C,hC,hE⟩ := IContDecomp.uniform hH h hs hk (isCompact_closedBall z r)
    (fun w hw => (hr' hw).2) m (fun w hw => by linarith [(hr' hw).1]) N
  refine ⟨C,hC,?_⟩
  filter_upwards [hE] with q hq
  exact fun w hw => hq b hb w (Metric.ball_subset_closedBall hw)

theorem identify (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hb : b ∈ params)
    (m j : ℕ) {G : ℂ → ℂ}
    (hG : Extends (fun w => InnerExpansion.coefficient H σ k w b j) G) :
    EqOn (expansion H σ k m j b) G (domain m) := by
  refine (analytic hH h hs hk hb m j).eqOn_of_preconnected_of_eventuallyEq
    (fun w hw => hG.2.1 w hw.2) (connected m)
    (positive (w := 1) (by norm_num) m) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 0 < (1:ℂ).re by norm_num))] with w hw
  change 0 < w.re at hw
  rw [← hG.2.2.2 w hw]
  have ho := original hH h hs hk (isCompact_singleton (x := w)) 0
    (by rintro _ rfl; simpa)
  simp only [Nat.cast_zero,add_zero] at ho
  refine unique hb (IContDecomp.uniform hH h hs hk isCompact_singleton
    (by rintro _ rfl; exact (positive hw m).2) m
    (by rintro _ rfl; linarith [(positive hw m).1])) ho ?_ j
  filter_upwards [actual hH h hs hk] with q hq
  exact ((hq b hb).2.1.2.2.2 w hw).symm

end Cue.IContIdentify
