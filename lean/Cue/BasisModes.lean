import Cue.SeriesSolution
import Cue.BasisSpan
import Cue.BasisLead
import Cue.OrdFinal

/-! # A common six-element Frobenius basis -/
noncomputable section
namespace Cue.BasisModes
open BasisRoots BasisCoordinates BasisSpan ResiduePhysical ResidueParameter Filter Set
open scoped Topology ContDiff

def op (k : ℂ) (σ : ℝ) (j : ℕ) (t : ℝ) := OrdBase.q k j (↑(1+σ*t)) * (σ:ℂ)^j

def table (k : ℂ) (c : Family) (σ : ℝ) : Family :=
  fun i t => (t:ℂ)^(exponent k i) * c i (σ*t)

def Normalized (c : Family) :=
  (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, c i 0 = 1) ∧
    ∀ i, ∃ a : ℕ → ℂ, SeriesGrowth.Growth a ∧ c i =ᶠ[𝓝 0] SeriesGrowth.value a 1

theorem power (l : ℂ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun y : ℝ => (y:ℂ)^l) t := by
  have he : (fun y : ℝ => (y:ℂ)^l) =ᶠ[𝓝 t] (fun y => Complex.exp ((Real.log y:ℂ) * l)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    have hp : 0 < y := hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      Complex.ofReal_log hp.le]
  exact (Complex.contDiff_exp.contDiffAt.comp t ((Complex.ofRealCLM.contDiff.contDiffAt.comp t
    (contDiffAt_id.log ht.ne')).mul contDiffAt_const)).congr_of_eventuallyEq he

variable {k : ℂ}

theorem fundamental_of_nonresonant (hk : Cone.Nonresonant k) :
    ∃ c : Family, Normalized c ∧ ∀ i : Bool, ∀ f : ℝ → ℂ,
      (∀ᶠ t in 𝓝[>] (0:ℝ), Solves (op k (sign i)) f t) →
      ∃ v : Fin 6 → ℂ, ∀ᶠ t in 𝓝[>] (0:ℝ), f t = ∑ j, table k c (sign i) j t * v j := by
  choose c hc h0 hs he using fun j => SeriesSolution.both_of_nonresonant hk (root k j)
  refine ⟨c,⟨hc,h0,hs⟩,?_⟩
  intro i f hf
  have hi : sign i = 1 ∨ sign i = -1 := by cases i <;> simp [sign]
  have hn : sign i ≠ 0 := by rcases hi with h|h <;> rw [h] <;> norm_num
  have ht : Tendsto (fun t => 1 + sign i * t) (𝓝[>] (0:ℝ)) (𝓝[≠] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_const.add (continuous_const.mul continuous_id) :
        Continuous (fun t => 1 + sign i * t)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show 1 + sign i * t ≠ 1 by simpa using mul_ne_zero hn (show 0 < t from ht).ne'
  have hd := det_ne_of_nonresonant hk (table k c (sign i)) (fun j => (he j _ hi).2)
  have hy : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, Solves (op k (sign i)) (table k c (sign i) j) t := by
    apply eventually_all.mpr
    intro j
    filter_upwards [self_mem_nhdsWithin,(he j _ hi).1] with t hp he'
    refine ⟨?_,he'⟩
    exact ((power _ hp).mul ((hc j).comp (contDiff_const.mul contDiff_id)).contDiffAt).of_le
      (show (↑(6 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  apply span (a := op k (sign i))
  filter_upwards [hf,hd,ht.eventually (BasisLead.point_of_c_ne (EdgeFactors.c_ne_of_nonresonant hk)),hy] with t hf' hd' hn' hy'
  exact ⟨hd',mul_ne_zero hn' (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)),hf',hy'⟩

theorem fundamental (hk : k ∈ domain) :
    ∃ c : Family, Normalized c ∧ ∀ i : Bool, ∀ f : ℝ → ℂ,
      (∀ᶠ t in 𝓝[>] (0:ℝ), Solves (op k (sign i)) f t) →
      ∃ v : Fin 6 → ℂ, ∀ᶠ t in 𝓝[>] (0:ℝ), f t = ∑ j, table k c (sign i) j t * v j :=
  fundamental_of_nonresonant hk.2

end Cue.BasisModes
