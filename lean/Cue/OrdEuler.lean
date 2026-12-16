import Cue.OrdStir
import Cue.Results

/-! # Expanding the Euler operator in ordinary derivatives

Only a finite jet around the evaluation point is needed. -/
noncomputable section
namespace Cue.OrdEuler
open OrdBase OrdStir Complex Filter
open scoped Topology ContDiff

variable {x : ℝ} {f : ℝ → ℂ} {n j : ℕ}

def term (f : ℝ → ℂ) (j : ℕ) (x : ℝ) :=
  (Real.exp x:ℂ)^j * iteratedDeriv j f (Real.exp x)

theorem deriv_at {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (hj : j < 6) :
    DifferentiableAt ℝ (iteratedDeriv j f) x := by
  rw [← differentiableWithinAt_univ,← iteratedDerivWithin_univ]
  exact hf.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
    (by exact_mod_cast hj) (by simp)

theorem term_deriv (hf : ContDiffAt ℝ 6 f (Real.exp x)) (hj : j < 6) :
    HasDerivAt (term f j) ((j:ℂ)*term f j x + term f (j+1) x) x := by
  have he := Real.hasDerivAt_exp x
  have h := (deriv_at hf hj).hasDerivAt.scomp x he
  convert (he.ofReal_comp.fun_pow j).fun_mul h using 1
  simp only [term,Function.comp_apply,Complex.real_smul,iteratedDeriv_succ]
  cases j <;> simp only [Nat.succ_sub_one,Nat.cast_zero,Nat.cast_succ,pow_succ] <;> ring

theorem move (a : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), stir n j * ((j:ℂ)*a j + a (j+1))) =
    ∑ j ∈ Finset.range (n+2), stir (n+1) j * a j := by
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => stir (n+1) j * a j)]
  have h : (∑ j ∈ Finset.range (n+1), stir n j * ((j:ℂ)*a j)) =
      ∑ j ∈ Finset.range (n+1), stir n (j+1) * (((j:ℂ)+1)*a (j+1)) := by
    have he := Finset.sum_range_succ' (fun j => stir n j * ((j:ℂ)*a j)) (n+1)
    rw [Finset.sum_range_succ] at he
    simpa only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.cast_succ,
      stir_zero (Nat.lt_succ_self n)] using he
  rw [h,← Finset.sum_add_distrib,stir,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [stir]
  ring

theorem euler (hf : ContDiffAt ℝ 6 f (Real.exp x)) (hn : n ≤ 6) :
    iteratedDeriv n (fun y => f (Real.exp y)) x =
      ∑ j ∈ Finset.range (n+1), stir n j * term f j x := by
  induction n generalizing x with
  | zero => simp [term,stir]
  | succ n ih =>
    have he : iteratedDeriv n (fun y => f (Real.exp y)) =ᶠ[𝓝 x]
        fun y => ∑ j ∈ Finset.range (n+1), stir n j * term f j y := by
      filter_upwards [(Real.continuous_exp.tendsto x).eventually
        (hf.eventually (by simp))] with y hy using ih hy (by omega)
    have hd (j : ℕ) (hj : j ∈ Finset.range (n+1)) := (term_deriv (j := j) hf
      (by rw [Finset.mem_range] at hj; omega)).const_mul (stir n j)
    rw [iteratedDeriv_succ,he.deriv_eq,(HasDerivAt.fun_sum hd).deriv]
    exact move (fun i => term f i x) n

theorem standard (k : ℂ) (hf : ContDiffAt ℝ 6 f (Real.exp x)) :
    (∑ i ∈ Finset.range 7, Gauge.q k i (exp x) * iteratedDeriv i (fun y => f (Real.exp y)) x) =
      ∑ j ∈ Finset.range 7, q k j (Real.exp x) * iteratedDeriv j f (Real.exp x) := by
  simp only [q,Finset.sum_mul,← ofReal_exp]
  rw [Finset.sum_comm (s := Finset.range 7) (t := Finset.range 7)]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := Finset.mem_range.mp hi
  rw [euler hf (by omega),Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range 7, Gauge.q k i (Real.exp x) * (stir i j * term f j x) := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [stir_zero (show i < j by omega)]
    _ = _ := by simp [term,mul_assoc]

end Cue.OrdEuler
