import Cue.OrdGlueFull
import Cue.PrincipalRatios

/-! # Two pointwise expansions using only exterior Mellin amplitudes

The signed variable is +t outside and −t inside. The fractional powers
use the positive distance t on both sides. The common four power series
are holomorphic at zero and have one geometric truncation estimate. -/
noncomputable section
namespace Cue.StepExpansion
open Complex Cone EdgeResidue ResidueParameter ResiduePhysical
open OrdGlueSeries OrdGlueBounds OrdGlueValue FormalMultilinearSeries
open scoped Real

def series (a : Seq) (z : ℂ) := ∑' n, a n * z^n

structure Control (C R : ℝ) (a : Seq) : Prop where
  bound : Good C R a
  analytic : AnalyticAt ℂ (series a) 0
  converges : ∀ z : ℂ, ‖z‖ ≤ 1/(2*R) → HasSum (fun n => a n * z^n) (series a z)

theorem control {C R : ℝ} {a : Seq} (hc : 0 ≤ C) (hr : 1 ≤ R) (ha : Good C R a) :
    Control C R a := by
  have hp := zero_lt_one.trans_le hr
  have hg : SeriesGrowth.Growth a := ⟨C,R,hc,hp,ha⟩
  have he : series a = (ofScalarsSum a : ℂ → ℂ) := by
    funext z
    simp [series,ofScalars_sum_eq]
  refine ⟨ha,he.symm ▸ hg.analytic,fun z hz => ?_⟩
  have hd : R*‖z‖ < 1 := by
    rw [le_div_iff₀ (by positivity)] at hz
    linarith
  apply Summable.hasSum
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hd).mul_left C)
  intro n
  rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

theorem real_value (a : Seq) (t : ℝ) : SeriesGrowth.value a 1 t = series a t := by
  simp [SeriesGrowth.value,SeriesGrowth.x,series]

def outside (k : ℂ) (t : ℝ) (u v w z : ℂ) :=
  u + (t:ℂ)^(-w₄ k)*v*amplitude false .triple k +
    (t:ℂ)^(-w₃ k)*w*amplitude false .radial k +
    (t:ℂ)^(-w₂ k)*z*amplitude false .pair k

def inside (k : ℂ) (t : ℝ) (u v w z : ℂ) :=
  u + (t:ℂ)^(-w₄ k)*v*amplitude false .triple k +
    (t:ℂ)^(-w₃ k)*w*(2*cos (π*k)*amplitude false .radial k) +
    (t:ℂ)^(-w₂ k)*z*(-cot (π*k)*amplitude false .pair k)

def outerBound (k : ℂ) :=
  1 + ‖amplitude false .triple k‖ + ‖amplitude false .radial k‖ + ‖amplitude false .pair k‖

def innerBound (k : ℂ) :=
  1 + ‖amplitude false .triple k‖ + ‖2*cos (π*k)*amplitude false .radial k‖ +
    ‖-cot (π*k)*amplitude false .pair k‖

/-- Both identities hold for every t on the stated interval. In particular
no quotient by a possibly vanishing amplitude is taken. -/
def Statement (k : ℂ) : Prop :=
  ∃ (f g₄ g₃ g₂ : Seq) (C R : ℝ), 0 ≤ C ∧ 1 ≤ R ∧
    g₄ 0 = 1 ∧ g₃ 0 = 1 ∧ g₂ 0 = 1 ∧
    Control C R f ∧ Control C R g₄ ∧ Control C R g₃ ∧ Control C R g₂ ∧
    ∀ t : ℝ, 0 < t → t ≤ 1/(2*R) →
      Physical.original k (1+t) =
        outside k t (series f t) (series g₄ t) (series g₃ t) (series g₂ t) ∧
      Physical.original k (1-t) =
        inside k t (series f (-t)) (series g₄ (-t)) (series g₃ (-t)) (series g₂ (-t)) ∧
      ∀ N : ℕ,
        ‖Physical.original k (1+t) - outside k t
          (trunc f N t) (trunc g₄ N t) (trunc g₃ N t) (trunc g₂ N t)‖ ≤
            2*C*(R*t)^N * outerBound k ∧
        ‖Physical.original k (1-t) - inside k t
          (trunc f N (-t)) (trunc g₄ N (-t)) (trunc g₃ N (-t)) (trunc g₂ N (-t))‖ ≤
            2*C*(R*t)^N * innerBound k

theorem expansion {k : ℂ} (hk : k ∈ domain)
    (h : ∀ f, amplitude true f k = PrincipalRatios.ratio f k * amplitude false f k) :
    Statement k := by
  obtain ⟨f,g₄,g₃,g₂,C,R,hc,hr,h₄,h₃,h₂,hf,hg₄,hg₃,hg₂,he⟩ := OrdGlueFull.both hk
  refine ⟨f,g₄,g₃,g₂,C,R,hc,hr,h₄,h₃,h₂,control hc hr hf,control hc hr hg₄,
    control hc hr hg₃,control hc hr hg₂,fun t ht hu => ?_⟩
  have ho := he false t ht hu
  have hi := he true t ht hu
  simp only [show sign false = 1 by rfl,one_mul,real_value,combine,factor] at ho
  simp only [show sign true = -1 by rfl,neg_one_mul,← sub_eq_add_neg,real_value,ofReal_neg,combine,factor,
    h,PrincipalRatios.ratio,one_mul] at hi
  exact ⟨ho.1,hi.1,fun N => ⟨ho.2 N,hi.2 N⟩⟩

end Cue.StepExpansion
