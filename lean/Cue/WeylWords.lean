import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite-dimensional route from matrix Haar measure to the Weyl integral

It suffices to determine the joint polynomial moments of the trace and
determinant. The first-order integration by parts identity below reduces
the total trace degree. The angular and matrix proofs will be independent. -/
noncomputable section
namespace Cue.WeylWords
open Complex
open scoped ComplexConjugate

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℂ

def word (p q a b : ℕ) (x d : ℂ) :=
  x^p * (conj x)^q * d^a * (conj d)^b

def dx (p q a b : ℕ) (x d : ℂ) := (p:ℂ) * word (p-1) q a b x d
def dy (p q a b : ℕ) (x d : ℂ) := (q:ℂ) * word p (q-1) a b x d
def xx (x d : ℂ) := -4*x^2 + 12*d*conj x
def xy (x : ℂ) := 18 - 2*x*conj x

def residual (c : ℂ) (p q a b : ℕ) (x d : ℂ) :=
  -c*x*word p q a b x d + xx x d*dx p q a b x d + xy x*dy p q a b x d

def Loop (c : ℂ) (m : Table) :=
  ∀ p q a b : ℕ, (c + 4*p + 2*q)*m (p+1) q a b =
    12*p*m (p-1) (q+1) (a+1) b + 18*q*m p (q-1) a b

structure Relations (m : Table) : Prop where
  star : ∀ p q a b, conj (m p q a b) = m q p b a
  central : ∀ a b, m 0 0 a b = if a = b then 1 else 0
  loop : Loop 16 m

theorem expand (c : ℂ) (p q a b : ℕ) (x d : ℂ) :
    residual c p q a b x d =
    12*p*word (p-1) (q+1) (a+1) b x d + 18*q*word p (q-1) a b x d -
      (c+4*p+2*q)*word (p+1) q a b x d := by
  cases p <;> cases q <;>
    simp only [residual,xx,xy,dx,dy,word,Nat.cast_succ,Nat.cast_zero,pow_succ,
      Nat.add_sub_cancel,Nat.zero_sub] <;> ring

variable {m m' : Table}

theorem forward (h : Relations m) (h' : Relations m') {p q a b : ℕ}
    (ih : ∀ i j u v : ℕ, i+j < p+1+q → m i j u v = m' i j u v) :
    m (p+1) q a b = m' (p+1) q a b := by
  have hn : (16:ℂ) + 4*p + 2*q ≠ 0 := by
    intro ht
    have hu := congrArg re ht
    simp at hu
    linarith [Nat.cast_nonneg (α := ℝ) p,Nat.cast_nonneg (α := ℝ) q]
  apply mul_left_cancel₀ hn
  rw [h.loop,h'.loop,ih p (q-1) a b (by omega)]
  cases p with
  | zero => simp
  | succ p => rw [ih (p+1-1) (q+1) (a+1) b (by omega)]

theorem unique (h : Relations m) (h' : Relations m') : m = m' := by
  suffices hh : ∀ n p q a b : ℕ, p+q = n → m p q a b = m' p q a b by
    funext p q a b
    exact hh _ _ _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q a b hn
    cases p with
    | succ p =>
      exact forward h h' fun i j u v hij => ih _ (by omega) i j u v rfl
    | zero =>
      cases q with
      | zero => rw [h.central,h'.central]
      | succ q =>
        rw [← h.star,← h'.star]
        exact congrArg (starRingEnd ℂ) (forward h h' fun i j u v _ => ih _ (by omega) i j u v rfl)

end Cue.WeylWords
