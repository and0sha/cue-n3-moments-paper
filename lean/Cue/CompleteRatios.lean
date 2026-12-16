import Cue.LimitStrip
import Cue.LastStrip
import Cue.LastZero
import Cue.StepExpansion

/-! # The connection at the unit circle, equation (4.5)
The shift of the physical coefficients fixes three initially independent
periodic factors. The pair identity removes the extra moving pole for
the radial one, and both are needed for the triple identity. -/
noncomputable section
namespace Cue.CompleteRatios
open Filter MeasureTheory PrincipalPart LimitFill LimitDouble LimitPeriodic EdgeFactors
open EdgeResidue ResidueParameter PrincipalRatios LimitStrip EdgeMellin Complex
open scoped Topology Real

variable {f : Face} {k : ℂ} {n : ℕ}

theorem triple (hk : k ∈ domain) :
    amplitude true .triple k = amplitude false .triple k := by
  have hs := recurs .triple false
  have h₄ := StepFourth.vanish (VerticalTransport.radial_zero (recurs _ false))
    (fun _ hz => radial hz)
  obtain ⟨ha,h₀⟩ := LastZero.zero hs h₄
  exact LimitOther.triple (recurs _) (clear (fun hl hu => LastStrip.regular
    (LastQuarter.first pair hs) (LastQuarter.second pair hs) ha hs hl hu)) h₀ hk

theorem coefficient (hk : k ∈ domain) (f : Face) :
    amplitude true f k = ratio f k * amplitude false f k := by
  cases f
  · simpa only [ratio,one_mul] using triple hk
  · exact radial hk
  · exact pair k hk

theorem leading (hk : k ∈ domain) (f : Face) : Cancel f k :=
  (cancel_iff hk).mpr (coefficient hk f)

theorem three : Three := criterion.mpr (fun f _ hk => leading hk f)

theorem narrow (hk : SeriesSamples.Narrow k) (f : Face) :
    (∀ i, IntegrableOn (SeriesSamples.integrand i f k) (EdgeWeak.I i)) ∧
    SeriesSamples.N true f k = ratio f k * SeriesSamples.N false f k :=
  ⟨fun i => (SeriesSamples.integral i f hk).1,(integral_iff hk).mp (leading hk.1 f)⟩

open PrincipalFinal in
theorem integrals (hk : k ∈ domain) (hn : 0 < (root f k).re+n) :
    (∀ i, IntegrableOn (density i f n k) (EdgeWeak.I i)) ∧
    integral true f n k = ratio f k * integral false f n k := by
  refine ⟨fun i => (evaluate hk hn i).1,?_⟩
  rw [(evaluate hk hn true).2,(evaluate hk hn false).2,coefficient hk,mul_left_comm]

theorem cancellation (hk : k ∈ domain) (f : Face) (j : ℕ) :
    Regular (root f k - j) (fun w => transform true k w -
      ((-1:ℂ)^j * ratio f k) * transform false k w) :=
  PrincipalFinal.connection.mp three f k hk j

theorem ordinary (hk : k ∈ domain) (j : ℕ) :
    Regular (-↑j) (fun w => transform true k w - (-1:ℂ)^j * transform false k w) :=
  OrdGlueFull.ordinary hk j

theorem quotients (hk : k ∈ domain) (f : Face) :
    ∀ᶠ z in 𝓝[≠] k, amplitude false f z ≠ 0 ∧
      amplitude true f z / amplitude false f z = ratio f z :=
  germs.mp three f k hk

theorem expansions (hk : k ∈ domain) : StepExpansion.Statement k :=
  StepExpansion.expansion hk (coefficient hk)

end Cue.CompleteRatios
