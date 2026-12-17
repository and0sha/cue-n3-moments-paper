import Cue.ExteriorLimits

/-! # All parameter poles of the absolute coefficients are simple -/
noncomputable section
namespace Cue.ExteriorSimple
open EdgeFactors ExteriorOrders ExteriorReciprocal
open scoped Topology

theorem vanishes {a s : ℂ} : (atom a s).order = 1 ↔ ∃ m : ℕ, s = -m := by
  unfold atom
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by norm_num [ExteriorLaurent.unit]) h

theorem separated (a b s t : ℂ)
    (h : ∀ m n : ℕ, s = -m → t = -n → False) :
    (atom a s).order + (atom b t).order ≤ 1 := by
  have ha := atom_order a s
  have hb := atom_order b t
  by_contra hn
  obtain ⟨m,hm⟩ := vanishes.mp (show (atom a s).order = 1 by omega)
  obtain ⟨n,hn'⟩ := vanishes.mp (show (atom b t).order = 1 by omega)
  exact h m n hm hn'

theorem bottom_le (f : Face) (k : ℂ) : (bottom f k).order ≤ 1 := by
  cases f <;> simp only [bottom,ExteriorLaurent.Term.mul]
  · apply separated
    intro m n e h
    have h' : 2*(m:ℂ)+7 = 4*(n:ℂ) := by linear_combination 2*e-4*h
    have he : 2*m+7 = 4*n := by exact_mod_cast h'
    omega
  · have h₁ : (atom (-1) (-k-5/2)).order + (atom (-3) (-3*k-5)).order ≤ 1 := by
      apply separated
      intro m n e h
      have h' : 6*(m:ℂ) = 2*(n:ℂ)+5 := by linear_combination 6*e-2*h
      have he : 6*m = 2*n+5 := by exact_mod_cast h'
      omega
    have h₂ : (atom (-1) (-k-5/2)).order + (atom 1 (k+4)).order ≤ 1 := by
      apply separated
      intro m n e h
      have he := congrArg Complex.re e
      have hh := congrArg Complex.re h
      norm_num at he hh
      linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n]
    have h₃ : (atom (-3) (-3*k-5)).order + (atom 1 (k+4)).order ≤ 1 := by
      apply separated
      intro m n e h
      have he := congrArg Complex.re e
      have hh := congrArg Complex.re h
      norm_num at he hh
      linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n]
    omega
  · apply separated
    intro m n e h
    have he := congrArg Complex.re e
    have hh := congrArg Complex.re h
    norm_num at he hh
    linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n]

theorem top_nonneg (f : Face) (k : ℂ) : 0 ≤ (top f k).order := by
  have ha := atom_order (-1) (-k)
  have hb := atom_order (-1) (-k-7/2)
  have hc := atom_order (-1) (-k-1)
  have hd := atom_order 1 (k+3)
  cases f <;> simp only [top,ExteriorLaurent.Term.mul,ExteriorLaurent.unit,
    ExteriorLaurent.Term.sq] <;> omega

theorem simple (f : Face) (k : ℂ) : -1 ≤ (term f k).order :=
  show -1 ≤ (top f k).order - (bottom f k).order by
    linarith [top_nonneg f k,bottom_le f k]

theorem pole_iff (f : Face) (k : ℂ) :
    (term f k).order < 0 ↔ (top f k).order = 0 ∧ (bottom f k).order = 1 := by
  have h₁ := top_nonneg f k
  have h₂ := bottom_le f k
  simp only [term,ExteriorLaurent.Term.div]
  omega

end Cue.ExteriorSimple
