import Cue.ExteriorReciprocal

/-! # Explicit orders and first nonzero coefficients at every parameter

The argument of each atom is its slope and its value at the center.
Thus a simple zero of reciprocal gamma contributes the correct signed
slope, even during simultaneous cancellations in numerator and denominator. -/
noncomputable section
namespace Cue.ExteriorOrders
open Complex Cone Filter EdgeFactors AbsoluteForm ExteriorLaurent ExteriorReciprocal
open scoped Topology
variable {k : ℂ}

def prefactor : Face → ℂ
  | .triple => c₄
  | .radial => c₃
  | .pair => c₂

def top (f : Face) (k : ℂ) : ExteriorLaurent.Term :=
  ((unit (prefactor f * (AbsolutePositive.base f)^k)).mul (atom (-1) (-k)).sq).mul
    (match f with
    | .triple => atom (-1) (-k-7/2)
    | .radial => atom (-1) (-k-1)
    | .pair => atom 1 (k+3))

def bottom : Face → ℂ → ExteriorLaurent.Term
  | .triple => fun k => (atom (-2) (-2*k-9/2)).mul (atom (-1) (-k-4))
  | .radial => fun k => ((atom (-1) (-k-5/2)).mul (atom (-3) (-3*k-5))).mul (atom 1 (k+4))
  | .pair => fun k => (atom 1 (k+5/2)).mul (atom (-2) (-2*k-5/2))

def term (f : Face) (k : ℂ) := (top f k).div (bottom f k)

theorem prefactor_ne (f : Face) : prefactor f ≠ 0 := by
  intro h
  apply AbsoluteScale.cn f
  cases f <;> simp only [prefactor] at h <;>
    simp [AbsoluteScale.constant,AbsolutePositive.coefficient,h]

theorem front (f : Face) (k : ℂ) :
    Leading k (fun z => prefactor f * (AbsolutePositive.base f)^z)
      (unit (prefactor f * (AbsolutePositive.base f)^k)) := by
  have h : AbsolutePositive.base f ≠ 0 := by cases f <;> norm_num [AbsolutePositive.base]
  apply regular
  · have he : Differentiable ℂ (fun z : ℂ => (AbsolutePositive.base f)^z) :=
      fun _ => DifferentiableAt.const_cpow (by fun_prop) (Or.inl h)
    exact analyticAt_const.mul (he.analyticAt _)
  · exact mul_ne_zero (prefactor_ne f) (cpow_ne_zero_iff.mpr (.inl h))

theorem numerator (f : Face) (k : ℂ) : Leading k (P f) (top f k) := by
  have h := (front f k).mul (affine (k := k) (a := -1) (F := fun z => -z)
    (by norm_num) (by fun_prop) (fun z => by ring)).sq
  cases f with
  | triple => exact h.mul (affine (F := fun z => -z-7/2) (a := -1)
      (by norm_num) (by fun_prop) (fun z => by ring))
  | radial => exact h.mul (affine (F := fun z => -z-1) (a := -1)
      (by norm_num) (by fun_prop) (fun z => by ring))
  | pair => exact h.mul (affine (F := fun z => z+3) (a := 1)
      (by norm_num) (by fun_prop) (fun z => by ring))

theorem denominator (f : Face) (k : ℂ) : Leading k (Q f) (bottom f k) := by
  cases f <;> simp only [Q,bottom]
  all_goals repeat' apply Leading.mul
  all_goals apply affine <;> first | norm_num1; done | fun_prop | intro z; ring

theorem leading (f : Face) (k : ℂ) :
    Leading k (CompleteAbsolute.exterior f) (term f k) :=
  ((numerator f k).div (denominator f k)).congr (ExteriorContinuation.germs f k)

end Cue.ExteriorOrders
