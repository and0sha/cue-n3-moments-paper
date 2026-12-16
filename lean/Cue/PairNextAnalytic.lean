import Mathlib.Analysis.Complex.LocallyUniformLimit
import Cue.PairNextPhysical
import Cue.Haar

/-! # Holomorphy of the local pair coefficients in the Mellin variable

All jets are recovered as locally uniform limits of holomorphic
functions. No analyticity in the real gap or in the cutoff is needed.
-/
noncomputable section
namespace Cue.PairNextAnalytic

open Filter Set Metric MeasureTheory PairChart PairNextChart PairNextJac
open PairNextMoment PairNextTaylor PairNextExpansion
open scoped Topology ContDiff

/-- Extraction of holomorphic coefficients from a full asymptotic
expansion with uniform remainder estimates on an open set. -/
theorem extract {A : ℝ → ℂ → ℂ} {C : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hu : IsOpen U) (ha : ∀ᶠ q in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (A q) U)
    (hb : ∀ N : ℕ, ∃ M : ℝ, ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ w ∈ U,
      ‖A q w - ∑ j ∈ Finset.range N, (q:ℂ)^j * C j w‖ ≤ M*q^N) (n : ℕ) :
    DifferentiableOn ℂ (C n) U := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  let P := fun (q : ℝ) w => ∑ j ∈ Finset.range n, (q:ℂ)^j * C j w
  let B := fun (q : ℝ) w => (A q w - P q w) / (q:ℂ)^n
  have hB : ∀ᶠ q in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (B q) U := by
    filter_upwards [ha] with q hq
    have hP : DifferentiableOn ℂ (P q) U :=
      DifferentiableOn.fun_sum (fun j hj => (ih j (Finset.mem_range.mp hj)).const_mul _)
    exact (hq.sub hP).div_const _
  obtain ⟨M,hM⟩ := hb (n+1)
  have hconv : TendstoUniformlyOn B (C n) (𝓝[>] (0:ℝ)) U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun q : ℝ => M*q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id :
        Continuous (fun q : ℝ => M*q)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [hM, ht.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with q hq he hp
    intro w hw
    have hp' : 0 < q := hp
    have hn : (q:ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp'.ne')
    have hh := hq w hw
    rw [Finset.sum_range_succ, ← sub_sub] at hh
    rw [dist_comm, dist_eq_norm_sub]
    change ‖(A q w - P q w) / (q:ℂ)^n - C n w‖ < ε
    rw [div_sub' hn, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hp'.le, div_lt_iff₀ (pow_pos hp' n)]
    refine hh.trans_lt ?_
    rw [pow_succ', ← mul_assoc]
    exact mul_lt_mul_of_pos_right he (pow_pos hp' n)
  exact hconv.tendstoLocallyUniformlyOn.differentiableOn hB hu

variable {χ : Domain → ℂ} {k : ℂ} {α q γ : ℝ}

theorem analytic (hs : ∀ p, χ p ≠ 0 → ‖p.2‖ ≤ 1/2)
    (hi : Integrable (kernel k 1 χ α q)) (w : ℂ) :
    AnalyticAt ℂ (fun z => ∫ x, kernel k z χ α q x) w := by
  let S := closedBall (0:ℂ) (1/2)
  let P := fun x : ℂ => 1-x.re
  have hp : Continuous P := by unfold P; fun_prop
  have hn : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx
    have h : ‖x‖ ≤ 1/2 := by simpa [S,mem_closedBall] using hx
    exact ne_of_gt (by unfold P; linarith [Complex.re_le_norm x])
  have ha := Haar.analytic_power (k := w-1) (show IsCompact S from isCompact_closedBall _ _) hp
    (hi.integrableOn (s := S)) (.inr hn)
  have he : (fun z => ∫ x, kernel k z χ α q x) =
      fun z => Haar.powerIntegral volume S P (kernel k 1 χ α q) (z-1) := by
    funext z
    have hz (x : ℂ) (hx : x ∉ S) : kernel k z χ α q x = 0 := by
      have ho : χ ((α,q),x) = 0 := by
        by_contra h
        apply hx
        simpa [S,mem_closedBall] using hs ((α,q),x) h
      simp [kernel,integrand,H,ho]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,Haar.powerIntegral]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x _
    simp only [kernel,integrand,H,yPower,P,sub_self,Complex.cpow_zero, mul_one]
    ring
  rw [he]
  exact ha.comp (f := fun z => z-1) (analyticAt_id.sub analyticAt_const)

/-- A single chart for all k in the half-plane and all Mellin parameters.
The local Mellin integral is entire in w for small q. Each integrated jet
is entire, and the approximation is uniform on every compact set. -/
theorem entire (hγ : (1:ℂ) ≠ unit γ) :
    ∃ (g : Domain → ℂ) (R r ε : ℝ), Chart γ g R ∧ 0 < r ∧ 0 < ε ∧
      ∀ χ : Domain → ℂ, ContDiff ℝ ∞ χ → (∀ p, χ p ≠ 0 → ‖p.2‖ ≤ r) →
      ∀ k : ℂ, -1 < k.re →
        (∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ closedBall γ ε, ∀ q ∈ Icc 0 δ,
          ∀ w, AnalyticAt ℂ (fun z => ∫ x, kernel k z χ α q x) w) ∧
        (∀ α ∈ closedBall γ ε, ∀ j : ℕ, ∀ w : ℂ,
          AnalyticAt ℂ (fun z => term (F g k χ) k R (α,z) j) w) ∧
        ∀ K : Set ℂ, IsCompact K → ∀ N : ℕ, ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧
          ∀ α ∈ closedBall γ ε, ∀ w ∈ K, ∀ q ∈ Icc 0 δ, Integrable (kernel k w χ α q) ∧
            ‖(∫ x, kernel k w χ α q x) - approx (F g k χ) k R (α,w) N q‖ ≤ M*q^N := by
  obtain ⟨g,R,r,ε,hc,hr,hε,ha⟩ := expansion_all hγ
  refine ⟨g,R,min r (1/2),ε,hc,lt_min hr (by norm_num),hε,?_⟩
  intro χ hχ hs k hk
  have hx := ha χ hχ (fun p h => le_trans (hs p h) (min_le_left _ _)) k hk
  obtain ⟨δ,_,hδ,_,hb⟩ := hx {1} isCompact_singleton 0
  have hn (α) (hα : α ∈ closedBall γ ε) (q) (hq : q ∈ Icc 0 δ) :=
    analytic (fun p h => le_trans (hs p h) (min_le_right _ _))
      (((hb α hα 1 rfl).2 q hq).1)
  refine ⟨⟨δ,hδ,hn⟩,?_,?_⟩
  · intro α hα j w
    let U := ball w 1
    let A := fun q z => ∫ x, kernel k z χ α q x
    let C := fun (n : ℕ) z => term (F g k χ) k R (α,z) n / n.factorial
    have hd : ∀ᶠ q in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (A q) U := by
      filter_upwards [Icc_mem_nhdsGT hδ] with q hq
      exact fun z _ => (hn α hα q hq z).differentiableAt.differentiableWithinAt
    have hm (N : ℕ) : ∃ M : ℝ, ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ z ∈ U,
        ‖A q z - ∑ i ∈ Finset.range N, (q:ℂ)^i * C i z‖ ≤ M*q^N := by
      obtain ⟨d,M,hd,_,hN⟩ := hx (closedBall w 1) (isCompact_closedBall _ _) N
      refine ⟨M,?_⟩
      filter_upwards [Icc_mem_nhdsGT hd] with q hq
      intro z hz
      have hh := ((hN α hα z (ball_subset_closedBall hz)).2 q hq).2
      simpa only [A,C,approx,MixedTaylor.coeff,mul_div_assoc',div_mul_eq_mul_div]
        using hh
    have hh := ((extract isOpen_ball hd hm j).mul_const (j.factorial:ℂ)).analyticAt
      (ball_mem_nhds w (by norm_num : (0:ℝ) < 1))
    have hne : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    simpa only [C,div_mul_cancel₀ _ hne] using hh
  · intro K hK N
    obtain ⟨d,M,hd,hM,hN⟩ := hx K hK N
    exact ⟨d,M,hd,hM,fun α hα w hw => (hN α hα w hw).2⟩

end Cue.PairNextAnalytic
