import Cue.NoZeroStrip
import Cue.NoZeroFinal

/-! # Pointwise equation (4.5) for the Weyl integral and full pole cancellation -/
noncomputable section
namespace Cue.UnitConnection
open Filter PrincipalPart EdgeFactors EdgeResidue ResidueParameter EdgeMellin
open Complex PrincipalRatios PrincipalFinal MeasureTheory
open scoped Topology Real

variable {k : ℂ} {f : Face} {n : ℕ}

theorem nonzero (hk : k ∈ domain) (f : Face) : amplitude false f k ≠ 0 :=
  NoZeroFinal.nonzero f (NoZeroStrip.clears f) hk

theorem quotient (hk : k ∈ domain) (f : Face) :
    amplitude true f k / amplitude false f k = ratio f k :=
  (div_eq_iff (nonzero hk f)).mpr (CompleteRatios.coefficient hk f)

theorem eq45 (hl : -1 < k.re) (h₄ : ∀ m : ℤ, 4*k ≠ m) (h₃ : ∀ m : ℤ, 3*k ≠ m) :
    (∀ f, amplitude false f k ≠ 0) ∧
    amplitude true .triple k / amplitude false .triple k = 1 ∧
    amplitude true .radial k / amplitude false .radial k = 2*cos (π*k) ∧
    amplitude true .pair k / amplitude false .pair k = -cot (π*k) := by
  have hk : k ∈ domain := ⟨hl,h₄,h₃⟩
  exact ⟨nonzero hk,quotient hk .triple,quotient hk .radial,quotient hk .pair⟩

theorem integrals (hk : k ∈ domain) (hn : 0 < (root f k).re+n) :
    (∀ i, IntegrableOn (density i f n k) (EdgeWeak.I i)) ∧
    integral false f n k ≠ 0 ∧ integral true f n k / integral false f n k = ratio f k := by
  obtain ⟨hi,he⟩ := CompleteRatios.integrals hk hn
  have h : integral false f n k ≠ 0 := by
    rw [(evaluate hk hn false).2]
    exact mul_ne_zero (EdgeFactors.nonzero f n hk) (nonzero hk f)
  exact ⟨hi,h,(div_eq_iff h).mpr he⟩

theorem germs (hl : -1 < k.re) :
    ∀ᶠ z in 𝓝[≠] k, ∀ f, amplitude false f z ≠ 0 ∧
      EdgeResonance.ratio f z = ratio f z := by
  filter_upwards [CrossBasic.nearby hl] with z hz f
  exact ⟨nonzero hz f,quotient hz f⟩

theorem all_poles (hk : k ∈ domain) (j : ℕ) :
    Regular (-↑j) (fun w => transform true k w - (-1:ℂ)^j * transform false k w) ∧
    ∀ f, Regular (root f k - j) (fun w => transform true k w -
      ((-1:ℂ)^j * ratio f k) * transform false k w) :=
  ⟨CompleteRatios.ordinary hk j,fun f => CompleteRatios.cancellation hk f j⟩

end Cue.UnitConnection
