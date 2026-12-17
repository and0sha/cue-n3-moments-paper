import Cue.InversionLaurent

/-! # Exact conjugation of the two transposes on the half-line

Both distribution spaces use Lebesgue measure. Passing to logarithmic
coordinates accounts for the extra derivative of the Euler multiplier.
Inverting a test for the reversed operator includes an extra factor of
degree eleven. -/
noncomputable section
namespace Cue.InversionDual
open TopologicalSpace Filter Set DistributionTests DistributionDisk
  DistributionOrder DistributionAxis DistributionEquation InversionWeight Complex
open scoped Topology ContDiff

def L := Complex.log 9

def transpose (k : ℂ) (φ : ℝ → ℂ) (u : ℝ) :=
  ∑ j ∈ Finset.range 7, (-1:ℂ)^j *
    (Lebesgue.transposeStep^[j] (fun x : ℝ => Gauge.p k j x * φ x)) u

theorem localU : Local transpose := by
  intro l r φ h
  refine TestFamily.Family.sum (Finset.range 7) (G := fun j k x =>
    (-1 : ℂ)^j * (Lebesgue.transposeStep^[j] (fun y : ℝ => Gauge.p k j y * φ y)) x) ?_
  intro j
  exact ((TestFamily.coefficient_test h Input.P[j]!.denote).iter j).times (differentiable_const _)

abbrev U := adj localU
def SolvesU (k : ℂ) (A : D) := ∀ φ : Test, A (U φ k) = 0

theorem transpose_log (k : ℂ) (φ : Test) (t : ℝ) :
    WeakParts.adjoint (Lebesgue.pull φ) k t = Lebesgue.pull (U φ k) t := by
  change _ = Lebesgue.pull (transpose k φ) t
  unfold WeakParts.adjoint
  simp only [Lebesgue.pull,transpose, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Gauge.p k j x * φ x) :=
    ((TestFamily.coefficient_test (tested φ) Input.P[j]!.denote).test k).1
  have he : (fun y : ℝ => Gauge.p k j (exp y) * ((Real.exp y : ℂ) * φ (Real.exp y))) =
      Lebesgue.pull (fun x : ℝ => Gauge.p k j x * φ x) := by
    funext y
    rw [Lebesgue.pull,ofReal_exp]
    ring
  rw [he,Lebesgue.pull_iterate hs,Lebesgue.pull]
  ring

theorem pull (k e : ℂ) (φ : Test) (t : ℝ) :
    Lebesgue.pull (T L e k φ) t = (9:ℂ)^k * exp (2 * (-k) * (t:ℂ)) *
      exp ((2-e)*(t:ℂ)) * Lebesgue.pull φ (-t) := by
  rw [Lebesgue.pull,InversionWeight.eval,W,logSlope,Real.log_exp,L,
    ← Real.exp_neg,Lebesgue.pull,ofReal_exp,ofReal_exp,ofReal_neg,
    cpow_def_of_ne_zero (by norm_num : (9:ℂ) ≠ 0)]
  simp only [← mul_assoc,← exp_add]
  congr 2
  ring

theorem pull_dual (k : ℂ) (φ : Test) :
    Lebesgue.pull (T L 13 k φ) = WeakGauge.dual k (Lebesgue.pull φ) := by
  funext t
  rw [pull,WeakGauge.dual,← exp_nat_mul,ofReal_neg]
  congr 3
  push_cast
  ring

theorem injective : Function.Injective (fun φ : Test => Lebesgue.pull φ) := by
  intro φ ψ h
  ext s
  by_cases hs : 0 < s
  · have he := congrFun h (Real.log s)
    simp only [Lebesgue.pull,Real.exp_log hs] at he
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr hs.ne') he
  have hz (f : Test) : f s = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hs (f.tsupport_subset ht))
  rw [hz φ,hz ψ]

theorem conjugate (k : ℂ) (φ : Test) :
    U (T L 13 k φ) k = T L 2 k (S φ k) := by
  apply injective
  funext t
  dsimp only
  rw [← transpose_log,pull_dual,WeakGauge.dual_factor k (Lebesgue.pull_smooth φ.contDiff),
    Lebesgue.pull_transpose k φ.contDiff,pull]
  simp only [sub_self,zero_mul,exp_zero,mul_one]
  rfl

theorem equivalence (k : ℂ) (A B : D)
    (he : ∀ ψ : Test, B ψ = A (T (-L) 2 k ψ)) :
    Solves k A ↔ SolvesU k B := by
  constructor
  · intro h ψ
    obtain ⟨φ,rfl⟩ := surj L 13 k ψ
    rw [he,conjugate,inverse]
    exact h φ
  · intro h φ
    have hh := h (T L 13 k φ)
    rwa [he,conjugate,inverse] at hh

end Cue.InversionDual
