import Cue.AbsoluteFirst
import Cue.AbsoluteSecond
import Cue.AbsoluteModels

/-! # All three normalized coefficients of the physical moment at s = 1

The branch variable is t = s - 1 outside and t = 1 - s inside.
The explicitly displayed beta factors are their continued gamma quotients. -/
noncomputable section
namespace Cue.CompleteAbsolute
open Complex Cone Mellin EdgeFactors EdgeResidue ResidueParameter ResidueNormalized
open AbsoluteForm PrincipalCharts PrincipalRatios AbsoluteSecond
open scoped Real
variable {k : ℂ}

def thirdExterior (k : ℂ) :=
  (((2/3:ℝ)^(3/2:ℝ) : ℝ):ℂ) * (2:ℂ)^(2*k+5) / (4*(π:ℂ)^3) *
    beta Gamma (k+5/2) (1/2) * beta Gamma (1/2) (-k-1/2) *
    beta Gamma (3/2) (-2*k-5/2)

def exterior : Face → ℂ → ℂ
  | .triple => firstExterior
  | .radial => secondExterior
  | .pair => thirdExterior

theorem convert_formula (hk : Nonresonant k) (f : Face) : B f k = exterior f k := by
  cases f
  · exact AbsoluteFirst.triple hk
  · exact AbsoluteSecond.radial hk
  · exact (AbsoluteModels.pair hk).trans (pairExterior k)

theorem nonzero (hk : Nonresonant k) (f : Face) : exterior f k ≠ 0 := by
  cases f
  · exact firstExterior_ne hk
  · rw [← convert_formula hk,AbsoluteModels.radial hk]
    exact (gammaRatios hk).1
  · rw [← convert_formula hk,AbsoluteModels.pair hk]
    exact (gammaRatios hk).2.1

theorem outside (hk : k ∈ domain) (f : Face) : amplitude false f k = exterior f k :=
  (AbsoluteFix.exterior f hk).trans (convert_formula hk.2 f)

theorem inside (hk : k ∈ domain) (f : Face) : amplitude true f k = ratio f k * exterior f k :=
  (CompleteRatios.coefficient hk f).trans (congrArg _ (outside hk f))

theorem all_three (hl : -1 < k.re) (h₄ : ∀ m : ℤ, 4*k ≠ m) (h₃ : ∀ m : ℤ, 3*k ≠ m) :
    amplitude false .triple k = firstExterior k ∧
    amplitude false .radial k = secondExterior k ∧
    amplitude false .pair k = thirdExterior k := by
  have hk : k ∈ domain := ⟨hl,h₄,h₃⟩
  exact ⟨outside hk .triple,outside hk .radial,outside hk .pair⟩

theorem models (hk : Nonresonant k) (i : Bool) (f : Face) :
    expected i k (firstExterior k) f =
      if i then ratio f k * exterior f k else exterior f k := by
  obtain ⟨ha,hb,hc,hd⟩ := gammaRatios hk
  cases f with
  | triple => cases i <;> simp [expected,ratio,exterior]
  | radial =>
    rw [← convert_formula hk,AbsoluteModels.radial hk]
    cases i
    · rfl
    · exact (div_eq_iff ha).mp hc
  | pair =>
    rw [← convert_formula hk,AbsoluteModels.pair hk]
    cases i
    · rfl
    · exact (div_eq_iff hb).mp hd

theorem physical (hk : k ∈ domain) (i : Bool) (f : Face) :
    amplitude i f k = expected i k (firstExterior k) f := by
  rw [models hk.2]
  cases i
  · exact outside hk f
  · exact inside hk f

theorem residues (hk : k ∈ domain) (i : Bool) (f : Face) :
    Endpoint.HasResidue (EdgeMellin.transform i k) (root f k)
      (expected i k (firstExterior k) f) := by
  rw [← physical hk]
  exact residue i f hk

open MeasureTheory PrincipalFinal in
theorem integrals {n : ℕ} {f : Face} (hk : k ∈ domain)
    (hn : 0 < (root f k).re+n) (i : Bool) :
    IntegrableOn (density i f n k) (EdgeWeak.I i) ∧
    integral i f n k = tailProd f n k (root f k) * expected i k (firstExterior k) f := by
  rw [← physical hk]
  exact evaluate hk hn i

theorem five : SeriesSamples.Five := by
  refine ⟨SeriesSamples.of_all ?_,fun i => SeriesSamples.of_all ?_,
    fun i => SeriesSamples.of_all ?_⟩
  · intro z hz
    rw [SeriesSamples.eq true .triple hz,SeriesSamples.eq false .triple hz,
      CompleteRatios.triple hz.1]
  · intro z hz
    rw [SeriesSamples.eq i .radial hz,physical hz.1]
    rfl
  · intro z hz
    rw [SeriesSamples.eq i .pair hz,physical hz.1]
    rfl

theorem samples : ∃ z, EdgeRatios.Samples z := SeriesSamples.iff_samples.mp five

end Cue.CompleteAbsolute
