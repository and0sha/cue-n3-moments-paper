import Cue.OriginSeries

/-! # The convergent candidate satisfies the normalized equation

Matching all derivatives implies equality for the two analytic sides
of the equation for the candidate. We have yet to identify the smooth
angular integral with this analytic function. -/
noncomputable section
namespace Cue.OriginResidual
open Complex Filter Set OriginRadial OriginNormal OriginTaylor OriginRecurrence OriginSeries
open scoped ContDiff Topology

variable {R C x : ℝ} {k : ℂ} {f g : ℝ → ℂ}

theorem zero (hf : AnalyticAt ℝ f 0) (h : ∀ n, iteratedDeriv n f 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  rw [← analyticOrderAt_eq_top]
  by_contra hn
  let m := (analyticOrderAt f 0).toNat
  have he : (↑m:ℕ∞) = analyticOrderAt f 0 := ENat.coe_toNat hn
  have hl : (↑(m+1):ℕ∞) ≤ analyticOrderAt f 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr (fun n _ => h n)
  rw [← he] at hl
  exact Nat.not_succ_le_self m (by exact_mod_cast hl)

theorem determined (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (he : a f = a g) :
    f =ᶠ[𝓝 (0:ℝ)] g := by
  have hu (n : ℕ) : iteratedDeriv n (fun t => f t - g t) 0 = 0 := by
    rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_eq_zero]
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    exact (div_left_inj' hn).mp (congrFun he n)
  exact (zero (hf.sub hg) hu).mono fun _ h => sub_eq_zero.mp h

theorem analytic_powers (hf : AnalyticAt ℝ f x) (j : ℕ) : AnalyticAt ℝ (powD f j) x := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact ((ofRealCLM.analyticAt _).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).mul ih.deriv

theorem real_axis (k : ℂ) (hx : |x| < 1/3) : AnalyticAt ℝ (realF k) x :=
  OriginTaylor.restrict (radial k (by rwa [norm_real,Real.norm_eq_abs]))

theorem real_analytic (h : Bounds k R C) (hx : x ∈ Icc 0 R) : AnalyticAt ℝ (realF k) x :=
  real_axis k (by rw [abs_of_nonneg hx.1];exact hx.2.trans_lt h.small)

theorem lhs (h : Bounds k R C) : AnalyticOnNhd ℝ (powD (realF k) 6) (Icc 0 R) :=
  fun _ hx => analytic_powers (real_analytic h hx) _

theorem rhs_hol (h : Bounds k R C) : AnalyticOnNhd ℝ (rhs k (realF k)) (Icc 0 R) := by
  intro t ht
  have hn : ‖(t:ℂ)‖ ≤ R := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  apply Finset.analyticAt_fun_sum (f := fun j (x : ℝ) => B k j x * powD (realF k) j x)
  intro j _
  exact (OriginTaylor.restrict (h.hol j hn)).mul (analytic_powers (real_analytic h ht) j)

theorem equation (h : Bounds k R C) :
    EqOn (powD (realF k) 6) (rhs k (realF k)) (Icc 0 R) := by
  have h₀ : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,h.pos.le⟩
  apply (lhs h).eqOn_of_preconnected_of_eventuallyEq (rhs_hol h) isPreconnected_Icc h₀
  apply determined (lhs h _ h₀) (rhs_hol h _ h₀)
  have hf : ContDiffAt ℝ ∞ (realF k) 0 := (real_analytic h h₀).contDiffAt
  funext n
  rw [powers hf,taylor h hf,coefficients,recurrence h]

end Cue.OriginResidual
