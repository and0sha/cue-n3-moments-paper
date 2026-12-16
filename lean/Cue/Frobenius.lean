import Cue.Endpoint
import Cue.MellinFirst

/-!
The Mellin transform of a full four-term Frobenius expansion, §4.3.
Each amplitude is smooth and can include a smooth local cutoff. No
meromorphy or residue hypotheses on its transform are needed.
-/
open MeasureTheory Set Filter Asymptotics
open scoped Topology ContDiff
noncomputable section
namespace Cue.Frobenius

open Cue.Endpoint Cue.Cone

def continued (p : ℂ) (f : ℝ → ℂ) (w : ℂ) := ac f (w-p)
def mode (p : ℂ) (f : ℝ → ℂ) (t : ℝ) :=
  (t : ℂ) ^ (-p) * (Ioc 0 1).indicator f t

variable {p w k : ℂ} {f : ℝ → ℂ}

theorem mode_mellin (hf : ContDiff ℝ ∞ f) (hw : p.re < w.re) :
    HasMellin (mode p f) w (continued p f w) := by
  have hs : 0 < (w-p).re := by rw [Complex.sub_re]; linarith
  unfold mode continued
  rw [ac_eq_raw hf hs, raw_eq_mellin, sub_eq_add_neg]
  simp only [HasMellin, ← smul_eq_mul, MellinConvergent.cpow_smul, mellin_cpow_smul, and_true]
  simp_rw [MellinConvergent, ← indicator_smul, smul_eq_mul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply IntervalIntegrable.mul_continuousOn _ hf.continuous.continuousOn
  apply intervalIntegral.intervalIntegrable_cpow'
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.one_re]
  linarith

theorem mode_meromorphic (p : ℂ) (hf : ContDiff ℝ ∞ f) : Meromorphic (continued p f) :=
  fun z => (ac_meromorphic hf (z-p)).comp_analyticAt (g := fun t => t-p)
    (analyticAt_id.sub analyticAt_const)

theorem mode_residue (p : ℂ) (hf : ContDiff ℝ ∞ f) :
    HasResidue (continued p f) p (f 0) := by
  obtain ⟨g,hg,hb,he⟩ := residue_zero hf
  have hz : Tendsto (fun t => t-p) (𝓝[≠] p) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuousAt_id.sub (continuousAt_const (y := p)) :
        ContinuousAt (fun t : ℂ => t-p) p).continuousWithinAt (s := {p}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.mpr (show z ≠ p from hz)
  refine ⟨fun z => g (z-p), ?_, by simpa, ?_⟩
  · have h : AnalyticAt ℂ g (p-p) := by simpa
    exact h.comp (f := fun t => t-p) (analyticAt_id.sub analyticAt_const)
  · filter_upwards [hz.eventually he] with z he'
    simpa only [sub_zero] using he'

theorem mode_off (hf : ContDiff ℝ ∞ f) (hw : ∀ n : ℕ, w - p + n ≠ 0) :
    HasResidue (continued p f) w 0 :=
  zero_residue ((ac_regular hf hw).comp (f := fun t => t-p)
    (analyticAt_id.sub analyticAt_const))

/-- The entries include the amplitudes. In a normalized Frobenius
basis the three leading coefficients are F₄(0), F₃(0), F₂(0). -/
structure Expansion where
  F₀ : ℝ → ℂ
  F₄ : ℝ → ℂ
  F₃ : ℝ → ℂ
  F₂ : ℝ → ℂ
  h₀ : ContDiff ℝ ∞ F₀
  h₄ : ContDiff ℝ ∞ F₄
  h₃ : ContDiff ℝ ∞ F₃
  h₂ : ContDiff ℝ ∞ F₂

namespace Expansion
variable (e : Expansion)

def physical (k : ℂ) (t : ℝ) :=
  mode 0 e.F₀ t + mode (w₄ k) e.F₄ t + mode (w₃ k) e.F₃ t + mode (w₂ k) e.F₂ t

def transform (k : ℂ) (w : ℂ) :=
  continued 0 e.F₀ w + continued (w₄ k) e.F₄ w +
    continued (w₃ k) e.F₃ w + continued (w₂ k) e.F₂ w

private theorem sum_mellin {g : ℝ → ℂ} {b c : ℂ}
    (h : HasMellin f w b) (h' : HasMellin g w c) :
    HasMellin (fun t => f t + g t) w (b+c) := by
  rw [← h.2, ← h'.2]
  exact hasMellin_add h.1 h'.1

theorem original (hk : -1 < k.re) (hw : 0 < w.re) :
    HasMellin (e.physical k) w (e.transform k w) := by
  refine sum_mellin (sum_mellin (sum_mellin (mode_mellin e.h₀ (p := 0) hw)
    (mode_mellin e.h₄ ?_)) (mode_mellin e.h₃ ?_)) (mode_mellin e.h₂ ?_)
  all_goals norm_num [w₄, w₃, w₂]; linarith

theorem meromorphic (k : ℂ) : Meromorphic (e.transform k) := by
  intro z
  exact (((mode_meromorphic 0 e.h₀ z).add (mode_meromorphic _ e.h₄ z)).add
    (mode_meromorphic _ e.h₃ z)).add (mode_meromorphic _ e.h₂ z)

private theorem avoid (hk : Nonresonant k) (n : ℕ) :
    w₄ k - 0 + n ≠ 0 ∧ w₃ k - 0 + n ≠ 0 ∧ w₂ k - 0 + n ≠ 0 ∧
    w₄ k - w₃ k + n ≠ 0 ∧ w₃ k - w₄ k + n ≠ 0 ∧
    w₄ k - w₂ k + n ≠ 0 ∧ w₂ k - w₄ k + n ≠ 0 ∧
    w₃ k - w₂ k + n ≠ 0 ∧ w₂ k - w₃ k + n ≠ 0 := by
  obtain ⟨a,b,c⟩ := avoid_taylor hk (-(n : ℤ))
  have d := (avoid_translates hk (-2 * (n : ℤ))).1
  have e' := (avoid_translates hk (2 * (n : ℤ))).1
  have g := (avoid_translates hk (-(n : ℤ))).2.2
  have h := (avoid_translates hk n).2.2
  have i := (avoid_translates hk (2 * (n : ℤ))).2.1
  have j := (avoid_translates hk (-2 * (n : ℤ))).2.1
  push_cast at *
  refine ⟨fun u => a ?_, fun u => b ?_, fun u => c ?_, fun u => d ?_, fun u => e' ?_,
    fun u => g ?_, fun u => h ?_, fun u => i ?_, fun u => j ?_⟩
  all_goals first | linear_combination u | linear_combination -u

/-- The residues of the actual Mellin continuation pick out precisely
the three Frobenius coefficients, even for smooth cutoff amplitudes. -/
theorem residues (hk : Nonresonant k) :
    HasResidue (e.transform k) (w₄ k) (e.F₄ 0) ∧
    HasResidue (e.transform k) (w₃ k) (e.F₃ 0) ∧
    HasResidue (e.transform k) (w₂ k) (e.F₂ 0) := by
  have h := avoid hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).1)).add
      (mode_residue (w₄ k) e.h₄)).add (mode_off e.h₃ (fun n => (h n).2.2.2.1))).add
      (mode_off e.h₂ (fun n => (h n).2.2.2.2.2.1))
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).2.1)).add
      (mode_off e.h₄ (fun n => (h n).2.2.2.2.1))).add (mode_residue (w₃ k) e.h₃)).add
      (mode_off e.h₂ (fun n => (h n).2.2.2.2.2.2.2.1))
  · simpa only [zero_add, add_zero] using (((mode_off e.h₀ (p := 0) (fun n => (h n).2.2.1)).add
      (mode_off e.h₄ (fun n => (h n).2.2.2.2.2.2.1))).add
      (mode_off e.h₃ (fun n => (h n).2.2.2.2.2.2.2.2))).add (mode_residue (w₂ k) e.h₂)

end Expansion

end Cue.Frobenius
