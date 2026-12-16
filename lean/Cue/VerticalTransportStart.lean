import Cue.VerticalTransportStrip

/-! # Germs at the rightmost Mellin exponent

At the starting parameters the shifted indicial factors are all nonzero,
even though other, lower roots may be resonant. -/
noncomputable section
namespace Cue.VerticalTransportStart
open EdgeFactors EdgeResidue EdgeData Filter Complex VerticalTransportStrip
open scoped Topology

variable {f : Face} {k : ℂ}

/-- The pole and zero bounds are retained separately during transport. -/
def Order (f : Face) (k : ℂ) (m n : ℕ) :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G k ∧ ∀ᶠ z in 𝓝[≠] k, (z-k)^m * A f z = (z-k)^n * G z

theorem start (f : Face) (hl : -6 < k.re) (hu : k.re < 1)
    (hc : c k ≠ 0) (hp : 0 < (root f k).re)
    (hlft : (left f k).re < (root f k).re) (hrgt : (right f k).re < (root f k).re) :
    Order f k 0 0 := by
  have hrest (j : ℕ) : rest f k (root f k + j) ≠ 0 := by
    unfold rest
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hc) ?_) ?_) ?_) ?_) ?_
    all_goals
      intro he
      have hi := congrArg Complex.re he
      norm_num at hi
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn : tailProd f 26 k (root f k) ≠ 0 := by
    unfold tailProd CommonDen.denom
    apply mul_ne_zero (by simpa using hrest 0)
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [factor f,show root f k + j + 1 = root f k + ((j+1:ℕ):ℂ) by push_cast;ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by
      intro h
      have hh := congrArg Complex.re h
      simp only [add_re,natCast_re,Nat.cast_add,Nat.cast_one,one_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) j])) (hrest _)
  have ha : AnalyticAt ℂ (A f) k :=
    (analytic f hl hu).div ((diff_k f 26).analyticAt k) hn
  exact ⟨_,ha,Eventually.of_forall fun _ => rfl⟩

end Cue.VerticalTransportStart
