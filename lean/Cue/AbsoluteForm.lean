import Cue.AbsoluteGamma

/-! # Three meromorphic candidates with entire numerators and denominators

This presentation keeps the common poles at -4 and -5/2 explicit.
The denominator consists of reciprocal gamma functions. -/
noncomputable section
namespace Cue.AbsoluteForm
open Complex Cone EdgeFactors AbsoluteGamma
open scoped Real

def g (s : ℂ) := (Gamma s)⁻¹

theorem entire : Differentiable ℂ g := differentiable_one_div_Gamma
attribute [local fun_prop] entire

theorem next (s : ℂ) : g s = s * g (s+1) :=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s

def c₄ : ℂ := 81*U/(512*π)
def c₃ : ℂ := 27*U*S/(4*(π:ℂ)^2)
def c₂ : ℂ := 64*(π:ℂ)^2*K

def P : Face → ℂ → ℂ
  | .triple => fun k => c₄ * (9/4:ℂ)^k * g (-k)^2 * g (-k-7/2)
  | .radial => fun k => c₃ * (18:ℂ)^k * g (-k)^2 * g (-k-1)
  | .pair => fun k => c₂ * (16:ℂ)^k * g (-k)^2 * g (k+3)

def Q : Face → ℂ → ℂ
  | .triple => fun k => g (-2*k-9/2) * g (-k-4)
  | .radial => fun k => g (-k-5/2) * g (-3*k-5) * g (k+4)
  | .pair => fun k => g (k+5/2) * g (-2*k-5/2)

def B (f : Face) (k : ℂ) := P f k / Q f k

theorem analyticP (f : Face) : Differentiable ℂ (P f) := by
  have h (a : ℂ) (ha : a ≠ 0) : Differentiable ℂ (fun z : ℂ => a^z) :=
    fun _ => DifferentiableAt.const_cpow (by fun_prop) (Or.inl ha)
  cases f <;> simp only [P] <;> apply Differentiable.mul <;>
    first | apply Differentiable.mul; apply Differentiable.mul; exact differentiable_const _;
            apply h; norm_num; fun_prop | fun_prop

theorem analyticQ (f : Face) : Differentiable ℂ (Q f) := by
  cases f <;> simp only [Q] <;> fun_prop

theorem triple (k : ℂ) : B .triple k = c₄ * (9/4:ℂ)^k *
    (Gamma (-2*k-9/2)*Gamma (-k-4)) / (Gamma (-k)^2*Gamma (-k-7/2)) := by
  simp only [B,P,Q,g,div_eq_mul_inv,mul_inv,inv_inv,inv_pow]
  ring

theorem radial (k : ℂ) : B .radial k = c₃ * (18:ℂ)^k *
    (Gamma (-k-5/2)*Gamma (-3*k-5)*Gamma (k+4)) / (Gamma (-k)^2*Gamma (-k-1)) := by
  simp only [B,P,Q,g,div_eq_mul_inv,mul_inv,inv_inv,inv_pow]
  ring

theorem pair (k : ℂ) : B .pair k = c₂ * (16:ℂ)^k *
    (Gamma (k+5/2)*Gamma (-2*k-5/2)) / (Gamma (-k)^2*Gamma (k+3)) := by
  simp only [B,P,Q,g,div_eq_mul_inv,mul_inv,inv_inv,inv_pow]
  ring

end Cue.AbsoluteForm
