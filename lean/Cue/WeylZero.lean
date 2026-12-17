import Cue.WeylModel

/-! # Linear combinations under an integral with zero mean -/
noncomputable section
namespace Cue.WeylZero
open MeasureTheory Filter

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

structure ZeroMean (μ : Measure X) (f : X → ℂ) : Prop where
  integrable : Integrable f μ
  zero : (∫ x, f x ∂μ) = 0

theorem ZeroMean.add (hf : ZeroMean μ f) (hg : ZeroMean μ g) :
    ZeroMean μ (fun x => f x + g x) :=
  ⟨hf.integrable.add hg.integrable,by
    rw [integral_add hf.integrable hg.integrable,hf.zero,hg.zero,add_zero]⟩

theorem ZeroMean.sub (hf : ZeroMean μ f) (hg : ZeroMean μ g) :
    ZeroMean μ (fun x => f x - g x) :=
  ⟨hf.integrable.sub hg.integrable,by
    rw [integral_sub hf.integrable hg.integrable,hf.zero,hg.zero,sub_zero]⟩

theorem ZeroMean.times (hf : ZeroMean μ f) (c : ℂ) :
    ZeroMean μ (fun x => c*f x) :=
  ⟨hf.integrable.const_mul c,by rw [integral_const_mul c,hf.zero,mul_zero]⟩

theorem ZeroMean.replace (hf : ZeroMean μ f) (he : ∀ x, f x = g x) : ZeroMean μ g :=
  funext he ▸ hf

end Cue.WeylZero
