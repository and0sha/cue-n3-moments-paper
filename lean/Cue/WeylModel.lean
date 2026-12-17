import Cue.WeylWords
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! # Joint trace and determinant observables on a compact carrier -/
noncomputable section
namespace Cue.WeylModel
open Complex Filter Set MeasureTheory WeylWords
open scoped ComplexConjugate

structure Model (X : Type) [TopologicalSpace X] [MeasurableSpace X] where
  μ : Measure X
  fin : IsFiniteMeasure μ
  K : Set X
  compact : IsCompact K
  carried : ∀ᵐ x ∂μ, x ∈ K
  tr : X → ℂ
  dt : X → ℂ
  ct : Continuous tr
  cd : Continuous dt
  unit : ∀ x, dt x * conj (dt x) = 1

attribute [instance] Model.fin

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

def mean (m : Model X) (f : ℂ → ℂ → ℂ) := ∫ t, f (m.tr t) (m.dt t) ∂m.μ
def table (m : Model X) : Table := fun p q a b => mean m (word p q a b)

variable (m : Model X)

theorem Model.integrable {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : X → E} (h : Continuous f) : Integrable f m.μ := by
  obtain ⟨C,hC⟩ := m.compact.exists_bound_of_continuousOn h.continuousOn
  exact (integrable_const C).mono' h.aestronglyMeasurable
    (m.carried.mono fun t ht => hC t ht)

theorem integrable (p q a b : ℕ) :
    Integrable (fun t => word p q a b (m.tr t) (m.dt t)) m.μ := by
  apply m.integrable
  exact (((m.ct.pow _).mul (continuous_conj.comp m.ct |>.pow _)).mul
    (m.cd.pow _)).mul (continuous_conj.comp m.cd |>.pow _)

omit [OpensMeasurableSpace X] in
theorem star (p q a b : ℕ) :
    conj (table m p q a b) = table m q p b a := by
  unfold table mean
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [word,map_mul,map_pow,conj_conj]
  ring

omit [OpensMeasurableSpace X] in
theorem cancel (p q a b : ℕ) :
    table m p q (a+1) (b+1) = table m p q a b := by
  unfold table mean
  apply integral_congr_ae
  filter_upwards with t
  simp only [word,pow_succ]
  linear_combination (m.tr t ^ p * conj (m.tr t) ^ q * m.dt t ^ a *
    conj (m.dt t) ^ b) * m.unit t

omit [OpensMeasurableSpace X] in
theorem centre (h0 : table m 0 0 0 0 = 1)
    (h : ∀ a b : ℕ, a ≠ b → table m 0 0 a b = 0) (a b : ℕ) :
    table m 0 0 a b = if a = b then 1 else 0 := by
  split
  next he =>
    subst b
    induction a with
    | zero => exact h0
    | succ a ih => rw [cancel,ih]
  next he => exact h a b he

theorem loop {c : ℂ} (he : ∀ p q a b, mean m (residual c p q a b) = 0) :
    Loop c (table m) := by
  intro p q a b
  have h := he p q a b
  have h₁ := (integrable m (p-1) (q+1) (a+1) b).const_mul (12*(p:ℂ))
  have h₂ := (integrable m p (q-1) a b).const_mul (18*(q:ℂ))
  have h₃ := (integrable m (p+1) q a b).const_mul (c+4*p+2*q)
  simp only [mean,WeylWords.expand] at h
  rw [integral_sub (h₁.add'' h₂) h₃,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul,sub_eq_zero] at h
  exact h.symm

end Cue.WeylModel
