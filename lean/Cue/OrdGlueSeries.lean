import Cue.OrdGlue
import Cue.OrdGlueTail

/-! # Reindexing the three regular series into one Taylor series -/
noncomputable section
namespace Cue.OrdGlueSeries
open OrdGlueBounds OrdGlueJet SeriesGrowth BasisRoots

abbrev Seq := ℕ → ℂ

def Good (C R : ℝ) (a : Seq) := ∀ n : ℕ, ‖a n‖ ≤ C * R^n

def shift (a : Seq) : Seq
  | 0 => 0
  | n+1 => a n

structure Fits (C R : ℝ) (a : Seq) (f : ℝ → ℂ) : Prop where
  bound : Good C R a
  sum : ∀ x : ℝ, |x| ≤ 1/(2*R) → HasSum (fun n => a n * (x:ℂ)^n) (f x)

variable {a b : Seq} {C D R : ℝ} {f g : ℝ → ℂ}

theorem Good.converges (h : Good C R a) (hr : 1 ≤ R) {x : ℝ} (hx : |x| ≤ 1/(2*R)) :
    HasSum (fun n => a n * (x:ℂ)^n) (value a 1 x) := by
  have hR := zero_lt_one.trans_le hr
  have hd : R*|x| < 1 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  simp only [value,SeriesGrowth.x,Complex.ofReal_one,one_mul]
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hd).mul_left C)
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

theorem Fits.add (ha : Fits C R a f) (hb : Fits D R b g) :
    Fits (C+D) R (a+b) (fun x => f x + g x) := by
  constructor
  · intro n
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha.bound n) (hb.bound n))
  intro x hx
  simpa only [Pi.add_apply,add_mul] using (ha.sum x hx).add (hb.sum x hx)

theorem Fits.mul (ha : Fits C R a f) (v : ℂ) :
    Fits (C*‖v‖) R (fun n => a n*v) (fun x => f x*v) := by
  constructor
  · intro n
    rw [norm_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ha.bound n) (norm_nonneg _)
  intro x hx
  simp_rw [mul_right_comm (a _) v]
  exact (ha.sum x hx).mul_right v

theorem Fits.raise (ha : Fits C R a f) (hr : 1 ≤ R) :
    Fits C R (shift a) (fun x => (x:ℂ)*f x) := by
  constructor
  · intro n
    have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha.bound 0)
    have hp : 0 < R := zero_lt_one.trans_le hr
    cases n with
    | zero => simp [shift,hc]
    | succ n =>
      rw [shift,pow_succ,← mul_assoc]
      exact (ha.bound n).trans (le_mul_of_one_le_right (by positivity) hr)
  intro x hx
  apply (hasSum_nat_add_iff' 1).mp
  simp only [shift,Finset.sum_range_one,zero_mul,sub_zero,pow_succ',← mul_assoc]
  simp_rw [mul_comm (a _) (x:ℂ),mul_assoc]
  exact (ha.sum x hx).mul_left _

def ordinary (p : Coeff) (v : Fin 6 → ℂ) : Seq :=
  (fun n => p 0 n*v 0) + (fun n => shift (p 1) n*v 1) +
    (fun n => shift (shift (p 2)) n*v 2)

variable {c : Family} {p : Coeff}

theorem base (h : Estimates c p C R) (j : Fin 6) : Fits C R (p j) (c j) :=
  ⟨h.coeff j,fun x hx => by rw [h.value x hx j];exact Good.converges (h.coeff j) h.radius hx⟩

theorem regular (h : Estimates c p C R) (v : Fin 6 → ℂ) :
    Fits (C*‖v 0‖ + C*‖v 1‖ + C*‖v 2‖) R (ordinary p v) (part c v) := by
  have he := (((base h 0).mul (v 0)).add (((base h 1).raise h.radius).mul (v 1))).add
    ((((base h 2).raise h.radius).raise h.radius).mul (v 2))
  unfold part
  simpa only [ordinary,pow_two,mul_assoc] using he

theorem Fits.eq (ha : Fits C R a f) {x : ℝ} (hx : |x| ≤ 1/(2*R)) :
    f x = value a 1 x := by
  simpa [value,SeriesGrowth.x] using (ha.sum x hx).tsum_eq.symm

theorem Good.mono (ha : Good C R a) (hr : 1 ≤ R) (hd : C ≤ D) : Good D R a :=
  fun n => (ha n).trans (mul_le_mul_of_nonneg_right hd
    (pow_nonneg (zero_le_one.trans hr) _))

end Cue.OrdGlueSeries
