import Cue.AngleRegional
import Cue.OrdFinal

/-! # Classical and meromorphic versions of (3.2) on both interior intervals -/
noncomputable section
namespace Cue.InteriorEquation
open Filter Set Complex AnglePhysical AngleRegional AnglePoles AngleEntire
open scoped ContDiff Topology

def Ode (k : ℂ) (f : ℝ → ℂ) (s : ℝ) :=
  (∑ j ∈ Finset.range 7, OrdBase.q k j s * iteratedDeriv j f s) = 0

variable {s t : ℝ} {k : ℂ} {f g : ℝ → ℂ}

theorem poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (j : ℕ) :
    AnalyticAt ℂ (fun y => Gauge.q (f y) j (g y)) x := by
  unfold Gauge.q
  induction (Input.Q[j]!).denote using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p m hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_X',Gauge.coordinates]
    by_cases hu : m = 5
    · subst m; simp only [Function.update_self]; exact hg
    simp only [Function.update_of_ne hu]
    by_cases hk : m = 4
    · simp only [hk,if_true]; exact hf
    simp only [if_neg hk]
    exact analyticAt_const

theorem par (j : ℕ) (k : ℂ) (s : ℝ) :
    AnalyticAt ℂ (fun z => OrdBase.q z j s) k := by
  unfold OrdBase.q
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (poly analyticAt_id (analyticAt_const (v := (s:ℂ))) i).mul analyticAt_const

theorem mul {c : ℂ} (h : Ode k f s) : Ode k (fun t => c * f t) s := by
  unfold Ode at *
  simp only [iteratedDeriv_const_mul_field,← mul_assoc,mul_comm _ c]
  simpa only [Finset.mul_sum,← mul_assoc,mul_zero] using congrArg (fun z => c*z) h

theorem local_eq (h : Ode k f s) (he : f =ᶠ[𝓝 s] g) : Ode k g s := by
  unfold Ode at *
  simpa only [he.iteratedDeriv_eq] using h

theorem cleared (hs : inside s) (k : ℂ) : Ode k (main k) s := by
  have ha : AnalyticOnNhd ℂ (fun z =>
      ∑ j ∈ Finset.range 7, OrdBase.q z j s * iteratedDeriv j (main z) s) Set.univ := by
    intro z _
    exact Finset.analyticAt_fun_sum _ fun j _ => (par j z s).mul ((standard hs).analytic z j)
  apply ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ (4:ℂ)) _ (mem_univ k)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 3 < (4:ℂ).re by norm_num)] with z hz
  have hk : -1 < z.re := lt_trans (by norm_num) hz
  exact local_eq (mul (c := scale z^2) (k := z) (f := Physical.original z)
    (OrdFinal.original hs.1 (.inl hz)).2) (main_original hs hk).symm

theorem extended (hs : inside s) (k : ℂ) : Ode k (actual k) s :=
  mul (c := (scale k^2)⁻¹) (cleared hs k)

theorem physical (hs : inside s) (hk : -1 < k.re) :
    ContDiffAt ℝ ∞ (Physical.original k) s ∧ Ode k (Physical.original k) s :=
  ⟨AngleRegional.smooth hs hk,local_eq (extended hs k) (ordinary hs hk)⟩

theorem gauge (hf : ContDiffAt ℝ 6 f (Real.exp (-t)))
    (hg : ∀ y : ℝ, g y = (9:ℂ)^(-k)*(Real.exp y:ℂ)^(2*k)*f (Real.exp (-y)))
    (he : Ode k f (Real.exp (-t))) :
    ContDiffAt ℝ 6 g t ∧ ContDiffAt ℝ 6 (fun x => f (Real.exp x)) (-t) ∧
    (∑ i ∈ Finset.range 7, Gauge.p k i (exp t) * iteratedDeriv i g t) = 0 ∧
    (∑ j ∈ Finset.range 7, Gauge.q k j (exp (↑(-t:ℝ))) *
      iteratedDeriv j (fun x => f (Real.exp x)) (-t)) = 0 := by
  have hh : ContDiffAt ℝ 6 (fun x => f (Real.exp x)) (-t) :=
    hf.comp (-t) Real.contDiff_exp.contDiffAt
  have hd : ContDiffAt ℝ 6 g t := by
    have hx : g = fun y : ℝ => (9:ℂ)^(-k)*exp (2*k*(y:ℂ))*f (Real.exp (-y)) := by
      funext y
      rw [hg,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm (y:ℂ)]
    rw [hx]
    exact (contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp t
      (contDiffAt_const.mul ofRealCLM.contDiff.contDiffAt))).mul (hh.comp t contDiffAt_id.neg)
  have hu : (∑ j ∈ Finset.range 7, Gauge.q k j (exp (↑(-t:ℝ))) *
      iteratedDeriv j (fun x => f (Real.exp x)) (-t)) = 0 := by
    rw [OrdEuler.standard k hf]
    exact he
  exact ⟨hd,hh,(LogGauge.eq32 k (g := fun x => f (Real.exp x)) hd hg).mpr hu,hu⟩

theorem eq32 (hs : inside (Real.exp (-t))) (hk : -1 < k.re) :
    ContDiffAt ℝ 6 (Results.F k) t ∧ ContDiffAt ℝ 6 (Results.M k) (-t) ∧
    (∑ i ∈ Finset.range 7, Gauge.p k i (exp t) * iteratedDeriv i (Results.F k) t) = 0 ∧
    (∑ j ∈ Finset.range 7, Gauge.q k j (exp (↑(-t : ℝ))) *
      iteratedDeriv j (Results.M k) (-t)) = 0 :=
  gauge (f := Physical.original k) (g := Results.F k) ((physical hs hk).1.of_le
    (show (↑(6:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤:ℕ∞) from WithTop.coe_le_coe.mpr le_top))
    (Physical.moment_eq k) (physical hs hk).2

end Cue.InteriorEquation
