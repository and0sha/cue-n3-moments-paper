import Cue.InversionMeasure
import Cue.InteriorEquation

/-! # Classical Euler equations in the actual variables s and u

Only six real derivatives at the point are used. No leading coefficient
is divided out, including at apparent or parameter-dependent zeros. -/
noncomputable section
namespace Cue.EulerReal
open Complex Filter Set InversionMeasure
open scoped Topology ContDiff

def theta (f : ℝ → ℂ) (s : ℝ) := (s:ℂ) * deriv f s

def L (q : ℂ → ℕ → ℂ → ℂ) (k : ℂ) (f : ℝ → ℂ) (s : ℝ) :=
  ∑ j ∈ Finset.range 7, q k j s * (theta^[j] f) s

variable {f : ℝ → ℂ} {x t s : ℝ} {k : ℂ}

theorem from_exp (h : ContDiffAt ℝ 6 (fun y => f (Real.exp y)) t) :
    ContDiffAt ℝ 6 f (Real.exp t) := by
  have he : ContDiffAt ℝ 6 (fun y => f (Real.exp y)) (Real.log (Real.exp t)) :=
    by rwa [Real.log_exp]
  apply (he.comp _ (contDiffAt_id.log (Real.exp_pos t).ne')).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (Real.exp_pos t)] with y hy
  exact congrArg f (Real.exp_log hy).symm

theorem chain (n : ℕ) (hf : ContDiffAt ℝ (n:WithTop ℕ∞) f (Real.exp t)) :
    iteratedDeriv n (fun y => f (Real.exp y)) t = (theta^[n] f) (Real.exp t) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : ContDiffAt ℝ n (theta f) (Real.exp t) :=
      ofRealCLM.contDiff.contDiffAt.mul (hf.derivWithin (by simp))
    have he : deriv (fun y => f (Real.exp y)) =ᶠ[𝓝 t] fun y => theta f (Real.exp y) := by
      filter_upwards [(Real.continuous_exp.tendsto t).eventually
        (hf.eventually (by simp))] with y hy
      exact (((hy.differentiableAt (by simp)).hasDerivAt.scomp y
        (Real.hasDerivAt_exp y)).deriv).trans Complex.real_smul
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,Function.iterate_succ_apply]
    exact ih hd

theorem expand (q : ℂ → ℕ → ℂ → ℂ) (k : ℂ) (hf : ContDiffAt ℝ 6 f (Real.exp t)) :
    L q k f (Real.exp t) = ∑ j ∈ Finset.range 7,
      q k j (exp t) * iteratedDeriv j (fun y => f (Real.exp y)) t := by
  unfold L
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [chain j (hf.of_le (by exact_mod_cast hn)),ofReal_exp]

theorem ordinary (k : ℂ) (hs : 0 < s) (hf : ContDiffAt ℝ 6 f s) :
    L Gauge.q k f s = ∑ j ∈ Finset.range 7, OrdBase.q k j s * iteratedDeriv j f s := by
  have he : ContDiffAt ℝ 6 f (Real.exp (Real.log s)) := by rwa [Real.exp_log hs]
  simpa only [Real.exp_log hs] using (expand Gauge.q k he).trans (OrdEuler.standard k he)

def twist (k : ℂ) (f : ℝ → ℂ) (u : ℝ) := (9:ℂ)^(-k)*(u:ℂ)^(2*k)*f u⁻¹

theorem relation (k : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    twist k f (Real.exp y) = (9:ℂ)^(-k)*(Real.exp y:ℂ)^(2*k)*f (Real.exp (-y)) := by
  rw [twist,Real.exp_neg]

theorem gauge (k : ℂ) (hs : 0 < s) (hf : ContDiffAt ℝ 6 f s)
    (he : InteriorEquation.Ode k f s) :
    ContDiffAt ℝ 6 (twist k f) s⁻¹ ∧ L Gauge.q k f s = 0 ∧
      L Gauge.p k (twist k f) s⁻¹ = 0 := by
  let t := -Real.log s
  have hr : Real.exp (-t) = s := by simp [t,Real.exp_log hs]
  have hu : Real.exp t = s⁻¹ := by rw [show t = -Real.log s from rfl,Real.exp_neg,Real.exp_log hs]
  obtain ⟨hd,_,hp,_⟩ := InteriorEquation.gauge (t := t) (k := k)
    (f := f) (g := fun y => twist k f (Real.exp y)) (by rwa [hr]) (relation k f) (by rwa [hr])
  rw [← hu]
  have h := from_exp (f := twist k f) hd
  exact ⟨h,(ordinary k hs hf).trans he,(expand Gauge.p k h).trans hp⟩

end Cue.EulerReal
