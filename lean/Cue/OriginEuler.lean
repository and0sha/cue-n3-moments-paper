import Cue.OriginNormal

/-! # The complex Euler operator, including the center -/
noncomputable section
namespace Cue.OriginEuler
open Complex Filter Set Metric OrdBase OrdStir
open scoped Topology

def theta (f : ℂ → ℂ) (z : ℂ) := z * deriv f z
def term (f : ℂ → ℂ) (j : ℕ) (z : ℂ) := z^j * iteratedDeriv j f z
def L (k : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ j ∈ Finset.range 7, Gauge.q k j z * (theta^[j] f) z

variable {f g : ℂ → ℂ} {z : ℂ}

theorem regular (hf : AnalyticAt ℂ f z) (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem derivative (hf : AnalyticAt ℂ f z) (j : ℕ) :
    HasDerivAt (term f j) ((j:ℂ)*z^(j-1) * iteratedDeriv j f z +
      z^j * deriv (iteratedDeriv j f) z) z := by
  simpa only [term,mul_one] using
    ((hasDerivAt_id' z).fun_pow j).fun_mul (regular hf j).differentiableAt.hasDerivAt

theorem euler (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (theta^[n] f) z = ∑ j ∈ Finset.range (n+1), stir n j * term f j z := by
  induction n generalizing z with
  | zero => simp [term,stir]
  | succ n ih =>
    have he : theta^[n] f =ᶠ[𝓝 z] fun w =>
        ∑ j ∈ Finset.range (n+1), stir n j * term f j w := by
      filter_upwards [hf.eventually_analyticAt] with w hw using ih hw
    have hd (j : ℕ) (_ : j ∈ Finset.range (n+1)) :=
      ((derivative hf j).const_mul (stir n j))
    rw [Function.iterate_succ_apply',theta,he.deriv_eq,(HasDerivAt.fun_sum hd).deriv,
      Finset.mul_sum,← OrdEuler.move (fun i => term f i z) n]
    apply Finset.sum_congr rfl
    intro j _
    simp only [term,iteratedDeriv_succ]
    cases j <;> simp only [Nat.succ_sub_one,Nat.cast_zero,Nat.cast_succ,pow_succ] <;> ring

theorem ordinary (k : ℂ) (hf : AnalyticAt ℂ f z) :
    L k f z = ∑ j ∈ Finset.range 7, q k j z * iteratedDeriv j f z := by
  simp only [L,q,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range 7) (t := Finset.range 7)]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := Finset.mem_range.mp hi
  rw [euler hf,Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range 7, Gauge.q k i z * (stir i j * term f j z) := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [stir_zero (show i < j by omega)]
    _ = _ := by simp [term,mul_assoc]

theorem analytic (k : ℂ) (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (L k f) z := by
  have h (j : ℕ) : AnalyticAt ℂ (theta^[j] f) z := by
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact analyticAt_id.mul ih.deriv
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (InteriorEquation.poly analyticAt_const analyticAt_id j).mul (h j)

theorem unique {R : ℝ} (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (he : ∀ s ∈ Ioo (0:ℝ) R, f s = g s) :
    EqOn f g (ball 0 R) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    filter_upwards [eventually_mem_nhdsWithin] with t ht using ofReal_ne_zero.mpr (ne_of_gt ht)
  apply hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected
    (mem_ball_self hr)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with t hl hu using he t ⟨hl,hu⟩

end Cue.OriginEuler
