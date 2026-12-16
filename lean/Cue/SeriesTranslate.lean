import Cue.SeriesSamples
import Cue.SeriesPhysical

/-! # Mellin residues along the three complete translated progressions -/
noncomputable section
namespace Cue.SeriesTranslate
open Endpoint Filter Frobenius Cone ResidueParameter ResiduePhysical
open scoped Topology ContDiff

variable {k : ℂ}

theorem mode_at (p : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    HasResidue (continued p f) (p-j) (iteratedDeriv j f 0 / (j.factorial:ℂ)) := by
  rw [iteratedDeriv_eq_iterate]
  obtain ⟨g,hg,hb,he⟩ := residue_nonpos hf j
  have hs : p-j-p = -(j:ℂ) := by ring
  have hz : Tendsto (fun t => t-p) (𝓝[≠] (p-j)) (𝓝[≠] (-(j:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, hs] using (continuousAt_id.sub (continuousAt_const (y := p)) :
        ContinuousAt (fun t : ℂ => t-p) (p-j)).continuousWithinAt (s := {p-j}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hu
      apply hz
      change z - p = -(j:ℂ) at hu
      change z = p-j
      linear_combination hu
  refine ⟨fun z => g (z-p), ?_, by simp only [hs,hb], ?_⟩
  · have h : AnalyticAt ℂ g (p-j-p) := hs.symm ▸ hg
    exact h.comp (f := fun t => t-p) (analyticAt_id.sub analyticAt_const)
  · filter_upwards [hz.eventually he] with z he'
    rw [he',show z-p- -↑j = z-(p-j) by ring]
    rfl

theorem avoid (hk : Nonresonant k) (j n : ℕ) :
    w₄ k - j - 0 + n ≠ 0 ∧ w₃ k - j - 0 + n ≠ 0 ∧ w₂ k - j - 0 + n ≠ 0 ∧
    w₄ k - j - w₃ k + n ≠ 0 ∧ w₃ k - j - w₄ k + n ≠ 0 ∧
    w₄ k - j - w₂ k + n ≠ 0 ∧ w₂ k - j - w₄ k + n ≠ 0 ∧
    w₃ k - j - w₂ k + n ≠ 0 ∧ w₂ k - j - w₃ k + n ≠ 0 := by
  obtain ⟨a,b,c⟩ := avoid_taylor hk (-((n : ℤ)-j))
  have d := (avoid_translates hk (-2 * ((n : ℤ)-j))).1
  have e' := (avoid_translates hk (2 * ((n : ℤ)-j))).1
  have g := (avoid_translates hk (-((n : ℤ)-j))).2.2
  have h := (avoid_translates hk ((n:ℤ)-j)).2.2
  have i := (avoid_translates hk (2 * ((n : ℤ)-j))).2.1
  have j := (avoid_translates hk (-2 * ((n : ℤ)-j))).2.1
  push_cast at *
  refine ⟨fun u => a ?_, fun u => b ?_, fun u => c ?_, fun u => d ?_, fun u => e' ?_,
    fun u => g ?_, fun u => h ?_, fun u => i ?_, fun u => j ?_⟩
  all_goals first | linear_combination u | linear_combination -u


theorem residues (e : Expansion) (hk : Nonresonant k) (j : ℕ) :
    HasResidue (e.transform k) (w₄ k - ↑j) (iteratedDeriv j e.F₄ 0 / (j.factorial:ℂ)) ∧
    HasResidue (e.transform k) (w₃ k - ↑j) (iteratedDeriv j e.F₃ 0 / (j.factorial:ℂ)) ∧
    HasResidue (e.transform k) (w₂ k - ↑j) (iteratedDeriv j e.F₂ 0 / (j.factorial:ℂ)) := by
  have h := avoid hk j
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).1)).add
      (mode_at (w₄ k) e.h₄ j)).add (mode_off e.h₃ (fun n => (h n).2.2.2.1))).add
      (mode_off e.h₂ (fun n => (h n).2.2.2.2.2.1))
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).2.1)).add
      (mode_off e.h₄ (fun n => (h n).2.2.2.2.1))).add (mode_at (w₃ k) e.h₃ j)).add
      (mode_off e.h₂ (fun n => (h n).2.2.2.2.2.2.2.1))
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).2.2.1)).add
      (mode_off e.h₄ (fun n => (h n).2.2.2.2.2.2.1))).add
      (mode_off e.h₃ (fun n => (h n).2.2.2.2.2.2.2.2))).add (mode_at (w₂ k) e.h₂ j)


def entry (e : Expansion) : EdgeFactors.Face → ℝ → ℂ
  | .triple => e.F₄
  | .radial => e.F₃
  | .pair => e.F₂

theorem value {i : Bool} {e : Expansion} (hk : k ∈ domain)
    (h : (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] e.physical k)
    (f : EdgeFactors.Face) (j : ℕ) :
    HasResidue (EdgeMellin.transform i k) (EdgeFactors.root f k - j)
      (iteratedDeriv j (entry e f) 0 / (j.factorial:ℂ)) := by
  let p := EdgeFactors.root f k - j
  have hr : HasResidue (e.transform k) p
      (iteratedDeriv j (entry e f) 0 / (j.factorial:ℂ)) := by
    obtain ⟨a,b,c⟩ := residues e hk.2 j
    cases f
    · exact a
    · exact b
    · exact c
  let b := min 0 p.re - 1
  have hb : b < 0 := (sub_one_lt _).trans_le (min_le_left _ _)
  have hp : p ∈ ResidueWindow.region b := (sub_one_lt (min 0 p.re)).trans_le (min_le_right _ _)
  have hf : ResidueWindow.finite b (physical i WeylCutoff.χ k) k e := by
    apply WeylCutoff.finite hk.1
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [h,WeylCutoff.near.filter_mono nhdsWithin_le_nhds] with t ht ht'
    simp [physical,Strip.physical,ht',ht]
  have he : ResidueWindow.transform e (physical i WeylCutoff.χ k) k =ᶠ[𝓝 1]
      EdgeMellin.transform i k := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    exact (SeriesPhysical.original' hf hk.1 hb hw).2.symm.trans (EdgeResidue.actual i hk.1 hw).2
  have hs := ResidueWindow.continue_on (ResidueWindow.connected_region b) (ResidueWindow.meromorphic hf)
    (EdgeMellin.meromorphic i hk.1).meromorphicOn
    (show 1 ∈ ResidueWindow.region b from hb.trans (by norm_num)) he hp
  refine Connection.congr_residue ?_ hs
  have ha := hr.add (zero_residue (ResidueWindow.Tail.analytic hf hp))
  rw [add_zero] at ha
  exact ha

end Cue.SeriesTranslate
