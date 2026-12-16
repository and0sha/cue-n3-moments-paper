import Cue.SeriesMatch
import Cue.BasisMoment

/-! # Ordinary derivatives of exact Mellin amplitudes -/
noncomputable section
namespace Cue.SeriesMatchAll
open Filter ResiduePhysical Endpoint ResidueParameter Frobenius Cone
open scoped Topology

variable {k : ℂ} {i : Bool}

theorem residue {e : Expansion} (hk : k ∈ domain)
    (h : (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] e.physical k) (j : ℕ) :
    HasResidue (EdgeMellin.transform i k) (-↑j)
      (iteratedDeriv j e.F₀ 0 / (j.factorial:ℂ)) := by
  refine SeriesPhysical.ordinary hk.1 (sub_one_lt _) (BasisMoment.approx h _) ?_ ?_ ?_
  · intro n he
    apply (avoid_taylor hk.2 ((n:ℤ)-j)).1
    push_cast
    linear_combination -he
  · intro n he
    apply (avoid_taylor hk.2 ((n:ℤ)-j)).2.1
    push_cast
    linear_combination -he
  · intro n he
    apply (avoid_taylor hk.2 ((n:ℤ)-j)).2.2
    push_cast
    linear_combination -he

theorem jets {e : Bool → Expansion} (hk : k ∈ domain)
    (h : ∀ i : Bool, (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0]
      (e i).physical k) (i : Bool) {j : ℕ} (hj : j < 3) :
    iteratedDeriv j (e i).F₀ 0 = (sign i:ℂ)^j * iteratedDeriv j (e false).F₀ 0 := by
  obtain ⟨c,hc⟩ := SeriesMatch.matching hk hj
  have he (s : Bool) := (residue hk (h s) j).unique (hc s)
  have ht : iteratedDeriv j (e false).F₀ 0 / (j.factorial:ℂ) = c := by
    simpa [sign] using he false
  apply (div_left_inj' (show (j.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)).mp
  rw [mul_div_assoc,he,ht]

end Cue.SeriesMatchAll
