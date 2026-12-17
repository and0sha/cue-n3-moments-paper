import Cue.ExteriorLaurent

/-! # Leading term of a reciprocal gamma function of an affine argument -/
noncomputable section
namespace Cue.ExteriorReciprocal
open Complex Filter AbsoluteForm ExteriorLaurent
open scoped Topology

def zeroTerm (a : ℂ) (n : ℕ) : ExteriorLaurent.Term := ⟨1,a*(-1)^n*n.factorial⟩

open Classical in
def atom (a s : ℂ) : ExteriorLaurent.Term :=
  if h : ∃ m : ℕ, s = -m then zeroTerm a h.choose else unit (g s)

theorem at_zero (a : ℂ) (n : ℕ) : atom a (-n) = zeroTerm a n := by
  have he : ∃ m : ℕ, -(n:ℂ) = -m := ⟨n,rfl⟩
  have h : n = he.choose := by exact_mod_cast neg_injective he.choose_spec
  rw [atom,dif_pos he,← h]

variable {a k : ℂ} {F : ℂ → ℂ}

theorem simple (ha : a ≠ 0) (hf : AnalyticAt ℂ F k)
    (he : ∀ z, F z = a*(z-k)+F k) (n : ℕ) (hn : F k = -n) :
    Leading k (fun z => g (F z)) (zeroTerm a n) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero,neg_zero] at hn
    have h₁ : AnalyticAt ℂ (fun z => g (F z+1)) k :=
      (entire.analyticAt _).comp (hf.add analyticAt_const)
    refine ⟨fun z => a*g (F z+1),analyticAt_const.mul h₁,?_,?_,?_⟩
    · simpa [hn,g] using ha
    · simp [hn,g,zeroTerm]
    · filter_upwards with z
      rw [AbsoluteForm.next,show F z = a*(z-k) by rw [he z,hn,add_zero]]
      simp only [zeroTerm,zpow_one]
      ring
  | succ n ih =>
    have ht : F k ≠ 0 := by rw [hn];exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hn' : (fun z => F z+1) k = -(n:ℂ) := by simp only [hn,Nat.cast_succ];ring
    have hh := ih (F := fun z => F z+1) (hf.add analyticAt_const)
      (fun z => by dsimp only;linear_combination he z) hn'
    have hm := (regular hf ht).mul hh
    have hu : (unit (F k)).mul (zeroTerm a n) = zeroTerm a (n+1) := by
      simp only [ExteriorLaurent.Term.mul,unit,zeroTerm,hn,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        pow_succ,zero_add]
      congr 1
      ring
    rw [hu] at hm
    exact hm.congr (Eventually.of_forall fun z => (AbsoluteForm.next (F z)).symm)

theorem affine (ha : a ≠ 0) (hf : AnalyticAt ℂ F k)
    (he : ∀ z, F z = a*(z-k)+F k) :
    Leading k (fun z => g (F z)) (atom a (F k)) := by
  unfold atom
  split
  · rename_i h
    exact simple ha hf he _ h.choose_spec
  · rename_i h
    apply regular ((entire.analyticAt _).comp hf)
    exact inv_ne_zero (mt (Gamma_eq_zero_iff _).mp h)

theorem atom_order (a s : ℂ) :
    (atom a s).order = 0 ∨ (atom a s).order = 1 := by
  unfold atom
  split
  · exact .inr rfl
  · exact .inl rfl

end Cue.ExteriorReciprocal
