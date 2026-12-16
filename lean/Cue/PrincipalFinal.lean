import Cue.PrincipalRatios
import Cue.SeriesLadder
import Cue.OrdGlueFull

/-! # Connection coefficients as quotients of convergent integrals

The two integrals in each quotient use exactly the same finite shift
depth. They give unconditional cancellation on an entire progression.
Replacing their quotient by the proposed trigonometric function is
isolated in the last equivalence. -/
noncomputable section
namespace Cue.PrincipalFinal
open Filter MeasureTheory EdgeFactors EdgeResidue EdgeMellin ResidueParameter
open PrincipalPart PrincipalRatios
open scoped Topology

variable {k : ℂ} {f : Face} {n : ℕ}

def density (i : Bool) (f : Face) (n : ℕ) (k : ℂ) (s : ℝ) :=
  let u := root f k - 1 + ((n+1:ℕ):ℂ)
  let F := (EdgeRec.next k)^[n+1] (profile i)
  Physical.original k s * (EdgeTranspose.weight (ResiduePhysical.sign i) u s * F.val u s)

def integral (i : Bool) (f : Face) (n : ℕ) (k : ℂ) :=
  ∫ s in EdgeWeak.I i, density i f n k s

theorem evaluate (hk : k ∈ domain) (hn : 0 < (root f k).re+n) (i : Bool) :
    IntegrableOn (density i f n k) (EdgeWeak.I i) ∧
    integral i f n k = tailProd f n k (root f k) * amplitude i f k := by
  let F := (EdgeRec.next k)^[n+1] (profile i)
  have hz : 0 < (root f k - 1 + ((n+1:ℕ):ℂ)).re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    push_cast
    linarith
  refine ⟨EdgeRec.integrable hk.1 hz (F.property.1.radial _).continuous i,?_⟩
  rw [amp_eq i hk.1 hn (nonzero f n hk),answer,mul_div_cancel₀ _ (nonzero f n hk)]
  rfl

theorem cancel (hk : k ∈ domain) (hn : 0 < (root f k).re+n) (j : ℕ) :
    Regular (root f k - j) (fun w =>
      integral false f n k * transform true k w -
        ((-1:ℂ)^j * integral true f n k) * transform false k w) := by
  obtain ⟨b,_,hb⟩ := SeriesLadder.common hk
  apply (iff_zero (PrincipalPart.sub (scale (hb true f j) (integral false f n k))
    (scale (hb false f j) ((-1:ℂ)^j * integral true f n k)))).mpr
  rw [(evaluate hk hn true).2,(evaluate hk hn false).2]
  simp [ResiduePhysical.sign]
  ring

theorem quotient (hk : k ∈ domain) (hn : 0 < (root f k).re+n) :
    ∀ᶠ z in 𝓝[≠] k, (∀ i, IntegrableOn (density i f n z) (EdgeWeak.I i)) ∧
      integral false f n z ≠ 0 ∧
      amplitude true f z / amplitude false f z = integral true f n z / integral false f n z ∧
      ∀ j : ℕ, Regular (root f z - j) (fun w => transform true z w -
        ((-1:ℂ)^j * (integral true f n z / integral false f n z)) * transform false z w) := by
  have he : ∀ᶠ z in 𝓝 k, 0 < (root f z).re+n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root f).continuous).add continuous_const)).mem_nhds hn
  filter_upwards [PositiveGerm.germ f hk,(opened hk).filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with z hz hd hp
  have hx := evaluate hd hp
  refine ⟨fun i => (hx i).1,?_,?_,?_⟩
  · rw [(hx false).2]
    exact mul_ne_zero (nonzero f n hd) hz
  · rw [(hx true).2,(hx false).2,mul_div_mul_left _ _ (nonzero f n hd)]
  · apply (SeriesLadder.criterion hd _ _).mp
    rw [(hx true).2,(hx false).2,mul_div_mul_left _ _ (nonzero f n hd),div_mul_cancel₀ _ hz]

theorem connection : Three ↔ ∀ f, ∀ k ∈ domain, ∀ j : ℕ,
    Regular (root f k - j) (fun w => transform true k w -
      ((-1:ℂ)^j * ratio f k) * transform false k w) := by
  rw [criterion]
  exact forall_congr' fun f => forall_congr' fun k => forall_congr' fun hk =>
    (cancel_iff hk).trans (SeriesLadder.criterion hk f (ratio f k))

end Cue.PrincipalFinal
