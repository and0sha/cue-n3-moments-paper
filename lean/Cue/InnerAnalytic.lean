import Cue.InnerHolomorphic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Analyticity of every asymptotic coefficient

Uniform convergence after subtracting the preceding terms gives holomorphic
coefficients, even though the Taylor expansion was taken in a real variable.
The limit uses q > 0 throughout.
-/
noncomputable section
namespace Cue.InnerAnalytic

open InnerParameters InnerExpansion InnerFactor InnerMajorant InnerHolomorphic Set Filter
open scoped Topology ContDiff

theorem extract {V : Set ℂ} (ho : IsOpen V) {f : ℝ → ℂ → ℂ} {c : ℕ → ℂ → ℂ}
    (ha : ∀ᶠ q in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (f q) V)
    (he : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ w ∈ V,
      ‖f q w - ∑ j ∈ Finset.range n, (q:ℂ)^j * c j w‖ ≤ C*q^n) (j : ℕ) :
    DifferentiableOn ℂ (c j) V := by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    let F := fun (q : ℝ) w =>
      (f q w - ∑ j ∈ Finset.range n, (q:ℂ)^j * c j w)/(q:ℂ)^n
    have hv : TendstoUniformlyOn F (c n) (𝓝[>] 0) V := by
      obtain ⟨C,hC,hb⟩ := he (n+1)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hε' : 0 < ε/(C+1) := by positivity
      filter_upwards [hb,self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε')] with q hq hp hs
      intro w hw
      have hpos : 0 < q := hp
      have h := hq w hw
      rw [Finset.sum_range_succ,pow_succ] at h
      rw [dist_comm,dist_eq_norm]
      unfold F
      rw [div_sub' (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')),sub_sub,
        norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
        div_lt_iff₀ (by positivity)]
      apply h.trans_lt
      have hs' : C * q < ε := by
        have hq' := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp (show q < ε/(C+1) from hs)
        linarith
      simpa [mul_assoc,mul_left_comm,mul_comm] using mul_lt_mul_of_pos_right hs' (pow_pos hpos n)
    apply hv.tendstoLocallyUniformlyOn.differentiableOn _ ho
    filter_upwards [ha] with q hq
    exact (hq.sub (DifferentiableOn.fun_sum fun i hi =>
      (ih i (Finset.mem_range.mp hi)).const_mul ((q:ℂ)^i))).div_const _

variable {σ : ℝ} {K : Set Param} {H : Weight} {V : Set ℂ} {P : ℂ → Param}

def coeff (H : Weight) (σ : ℝ) (b : Z) (j : ℕ) (p : Param) :=
  coefficient (envelope H p) σ p.1 p.2 b j

theorem analytic_coeff (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p))
    (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    (ha : ∀ x, DifferentiableOn ℂ (fun w => H (P w,x)) V)
    {b : Z} (hB : b ∈ params) (j : ℕ) :
    AnalyticOnNhd ℂ (fun w => coeff H σ b j (P w)) V := by
  apply DifferentiableOn.analyticOnNhd _ ho
  apply extract ho (f := fun q w => value H σ q b (P w))
    (c := fun i w => coeff H σ b i (P w)) _ _ j
  · filter_upwards [analytic hH h hs hK hd ho hi hp ha] with q hq
    exact (hq b hB).differentiableOn
  intro n
  obtain ⟨C,hC,hc⟩ := InnerUniform.absolute hH h hs hK hd n
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with q hq
  exact fun w hw => (hq (P w) (hi hw) b hB).2.2.2

end Cue.InnerAnalytic
