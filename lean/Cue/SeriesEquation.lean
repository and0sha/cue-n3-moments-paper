import Cue.SeriesJets
import Cue.OrdBase

/-! # From a finite recurrence to a pointwise differential equation

The polynomial factor of each differentiated amplitude acts by a finite
sum of shifts. Summing the coefficient equations is justified before the
clearing factor at the regular singularity is divided out. -/
noncomputable section
namespace Cue.SeriesEquation
open JetBase SeriesGrowth Filter Set Complex
open scoped Topology ContDiff

variable {a : ℕ → ℂ} {σ t : ℝ} {k l : ℂ} {N : ℕ} {A : ℕ → ℕ → ℂ} {c : ℝ → ℂ}

theorem add_finite {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {s : Finset ℕ}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasSum_zero (β := ℕ) (α := ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem shifted (hs : Summable (fun n => a n * x σ t ^ n)) (b : ℂ) (m : ℕ) :
    HasSum (fun n => (if m ≤ n then b * a (n-m) else 0) * x σ t ^ n)
      (b * x σ t ^ m * value a σ t) := by
  apply (hasSum_nat_add_iff' m).mp
  rw [Finset.sum_eq_zero (fun n hn => by
    rw [if_neg (Nat.not_le.mpr (Finset.mem_range.mp hn)),zero_mul]),sub_zero]
  convert hs.hasSum.mul_left (b * x σ t ^ m) using 1
  funext n
  rw [if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel,pow_add]
  ring

def Rec (A : ℕ → ℕ → ℂ) (N : ℕ) (a : ℕ → ℂ) (l : ℂ) :=
  ∀ n : ℕ, ∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range N,
    (if m ≤ n then A j m * (falling (l+↑(n-m)) j * a (n-m)) else 0) = 0

def Factor (k : ℂ) (A : ℕ → ℕ → ℂ) (N : ℕ) :=
  ∀ j ∈ Finset.range 7, ∀ u : ℂ,
    OrdBase.q k j (1+u) * u^3 = u^j * ∑ m ∈ Finset.range N, A j m * u^m

theorem convolution (hr : Rec A N a l) (h : Growth a) (σ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), (∑ j ∈ Finset.range 7,
      (∑ m ∈ Finset.range N, A j m * x σ t ^ m) * value (coeff a l j) σ t) = 0 := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ∈ Finset.range 7,
      Summable (fun n => coeff a l j n * x σ t ^ n) :=
    (eventually_all_finset _).mpr (fun j _ => (h.jet l j).summable σ)
  filter_upwards [he] with t ht
  let F (j m n : ℕ) := (if m ≤ n then A j m * coeff a l j (n-m) else 0) * x σ t ^ n
  have hf (j : ℕ) (hj : j ∈ Finset.range 7) :
      HasSum (fun n => ∑ m ∈ Finset.range N, F j m n)
        ((∑ m ∈ Finset.range N, A j m * x σ t ^ m) * value (coeff a l j) σ t) := by
    rw [Finset.sum_mul]
    exact add_finite (fun m _ => shifted (ht j hj) _ _)
  have hs := add_finite hf
  have hz (n : ℕ) : (∑ j ∈ Finset.range 7, ∑ m ∈ Finset.range N, F j m n) = 0 := by
    simp only [F,coeff,← Finset.sum_mul,hr n,zero_mul]
  simp_rw [hz] at hs
  exact hs.unique hasSum_zero

theorem equation (hf : Factor k A N) (hr : Rec A N a l) (h : Growth a)
    (he : c =ᶠ[𝓝 0] value a σ) (hs : σ = 1 ∨ σ = -1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∑ j ∈ Finset.range 7, OrdBase.q k j (↑(1+σ*t)) *
      (σ:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t) = 0 := by
  have hd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range 7, (t:ℂ)^j *
      iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t / (t:ℂ)^l = value (coeff a l j) σ t :=
    (eventually_all_finset _).mpr (fun j _ => SeriesJets.scaled h he l j)
  filter_upwards [self_mem_nhdsWithin,hd,(convolution hr h σ).filter_mono nhdsWithin_le_nhds]
    with t ht hd' hc
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  have hx : x σ t ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (by rcases hs with rfl|rfl <;> norm_num)) ht'
  have hn : (t:ℂ)^l ≠ 0 := cpow_ne_zero_iff.mpr (.inl ht')
  apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero 3 hx) hn)
  rw [mul_zero,← hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hd' j hj,ofReal_add,ofReal_one,ofReal_mul]
  have hq := hf j hj (x σ t)
  rw [show ((1:ℂ)+(σ:ℂ)*t) = 1+x σ t by rfl]
  calc
    _ = OrdBase.q k j (1+x σ t) * x σ t ^ 3 *
        ((σ:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t) / (t:ℂ)^l := by ring
    _ = _ := by
      have heσ : (σ:ℂ)^j * (σ:ℂ)^j = 1 := by
        rw [← mul_pow,show (σ:ℂ)*σ = 1 by rcases hs with rfl|rfl <;> norm_num,one_pow]
      rw [hq]
      simp only [x,mul_pow]
      generalize (∑ m ∈ Finset.range N, A j m * ((σ:ℂ)^m * (t:ℂ)^m)) = v
      linear_combination (v * (t:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t / (t:ℂ)^l) * heσ

end Cue.SeriesEquation
