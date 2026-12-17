import Cue.AbsolutePhysical

/-! # Both pointwise series in the paper with all constants substituted -/
noncomputable section
namespace Cue.AbsoluteConnection
open Complex Cone EdgeFactors ResiduePhysical EdgeResidue ResidueParameter
open OrdGlueSeries OrdGlueBounds StepExpansion CompleteAbsolute Mellin AbsoluteSecond
open scoped Real

def coefficient (i : Bool) (k : ℂ) : Face → ℂ
  | .triple => firstExterior k
  | .radial => if i then 2*cos (π*k)*secondExterior k else secondExterior k
  | .pair => if i then -cot (π*k)*thirdExterior k else thirdExterior k

theorem coefficients {k : ℂ} (hk : k ∈ domain) (i : Bool) (f : Face) :
    amplitude i f k = coefficient i k f := by
  cases i
  · cases f <;> exact CompleteAbsolute.outside hk _
  · rw [CompleteAbsolute.inside hk]
    cases f <;> simp [coefficient,exterior,PrincipalRatios.ratio]

def combine (i : Bool) (k : ℂ) (t : ℝ) (u x y z : ℂ) :=
  u + (t:ℂ)^(-w₄ k)*x*coefficient i k .triple +
    (t:ℂ)^(-w₃ k)*y*coefficient i k .radial + (t:ℂ)^(-w₂ k)*z*coefficient i k .pair

def factor (i : Bool) (k : ℂ) :=
  1 + ‖coefficient i k .triple‖ + ‖coefficient i k .radial‖ + ‖coefficient i k .pair‖

/-- False is the exterior. Both signs use the same four holomorphic series.
The complex powers use the distance t > 0. The series argument is signed. -/
theorem both {k : ℂ} (hk : k ∈ domain) :
    ∃ (f g₄ g₃ g₂ : Seq) (C R : ℝ), 0 ≤ C ∧ 1 ≤ R ∧
      g₄ 0 = 1 ∧ g₃ 0 = 1 ∧ g₂ 0 = 1 ∧
      Control C R f ∧ Control C R g₄ ∧ Control C R g₃ ∧ Control C R g₂ ∧
      ∀ i : Bool, ∀ t : ℝ, 0 < t → t ≤ 1/(2*R) →
        Physical.original k (1+sign i*t) = combine i k t (series f (sign i*t))
          (series g₄ (sign i*t)) (series g₃ (sign i*t)) (series g₂ (sign i*t)) ∧
        ∀ N : ℕ, ‖Physical.original k (1+sign i*t) -
          combine i k t (trunc f N (sign i*t)) (trunc g₄ N (sign i*t))
            (trunc g₃ N (sign i*t)) (trunc g₂ N (sign i*t))‖ ≤
              2*C*(R*t)^N * factor i k := by
  obtain ⟨f,g₄,g₃,g₂,C,R,hc,hr,h₄,h₃,h₂,hf,hg₄,hg₃,hg₂,he⟩ := OrdGlueFull.both hk
  refine ⟨f,g₄,g₃,g₂,C,R,hc,hr,h₄,h₃,h₂,control hc hr hf,control hc hr hg₄,
    control hc hr hg₃,control hc hr hg₂,fun i t ht hu => ?_⟩
  simpa only [real_value,ofReal_mul,OrdGlueValue.combine,OrdGlueValue.factor,coefficients hk,
    combine,factor] using he i t ht hu

end Cue.AbsoluteConnection
