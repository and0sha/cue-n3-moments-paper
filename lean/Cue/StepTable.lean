import Cue.StepRate

/-! Extracting coefficients after a change of radial coordinate -/
noncomputable section
namespace Cue.StepTable
open EdgeFactors ResiduePhysical ResidueParameter Frobenius Filter Set Cone
open scoped ContDiff Topology

abbrev Slot := Option Face
abbrev Table := Slot → ℝ → ℂ
def a (k : ℂ) : Slot → ℂ
  | none => 0
  | some f => -root f k
def τ (i : Bool) := -sign i
def X (i : Bool) (t : ℝ) := τ i*t
def Smooth (c : Table) := ∀ s, ContDiff ℝ ∞ (c s)
def combine (k : ℂ) (t : ℝ) (c : Slot → ℂ) :=
  (t:ℂ)^a k none * c none + (t:ℂ)^a k (some .triple) * c (some .triple) +
  (t:ℂ)^a k (some .radial) * c (some .radial) + (t:ℂ)^a k (some .pair) * c (some .pair)
def total (i : Bool) (k : ℂ) (c : Table) (t : ℝ) := combine k t (fun s => c s (X i t))

variable {k : ℂ} {c : Table} {i : Bool}

def adjust (e : Expansion) (i : Bool) (c : Table) (h : Smooth c) : Expansion where
  F₀ t := e.F₀ t + c none (X i t)
  F₄ t := e.F₄ t + c (some .triple) (X i t)
  F₃ t := e.F₃ t + c (some .radial) (X i t)
  F₂ t := e.F₂ t + c (some .pair) (X i t)
  h₀ := e.h₀.add ((h _).comp (contDiff_const.mul contDiff_id))
  h₄ := e.h₄.add ((h _).comp (contDiff_const.mul contDiff_id))
  h₃ := e.h₃.add ((h _).comp (contDiff_const.mul contDiff_id))
  h₂ := e.h₂.add ((h _).comp (contDiff_const.mul contDiff_id))

theorem vanish (hk : k ∈ domain) (h : Smooth c)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), total i k c t = 0) (f : Face) (n : ℕ) :
    iteratedDeriv n (c (some f)) 0 = 0 := by
  obtain ⟨e,he₁,_⟩ := BasisMoment.expansion hk i
  have he₂ : (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0]
      (adjust e i c h).physical k := by
    filter_upwards [he,he₁,Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht ht' hm
    rw [ht']
    simp only [Expansion.physical,mode,adjust,indicator_of_mem hm,total,combine,a,root,neg_zero] at ht ⊢
    linear_combination -ht
  have hh := (SeriesTranslate.value hk he₁ f n).unique (SeriesTranslate.value hk he₂ f n)
  have hE : SeriesTranslate.entry (adjust e i c h) f =
      fun t => SeriesTranslate.entry e f t + c (some f) (X i t) := by cases f <;> rfl
  have h₁ : ContDiff ℝ ∞ (SeriesTranslate.entry e f) := by
    cases f
    · exact e.h₄
    · exact e.h₃
    · exact e.h₂
  have h₂ : ContDiff ℝ ∞ (fun t => c (some f) (X i t)) :=
    (h _).comp (contDiff_const.mul contDiff_id)
  have hn : (n:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)
  rw [hE,iteratedDeriv_fun_add (h₁.of_le hn).contDiffAt (h₂.of_le hn).contDiffAt,
    div_left_inj' (by exact_mod_cast Nat.factorial_ne_zero n)] at hh
  have hz := add_eq_left.mp hh.symm
  cases i <;> simpa [X,τ,sign,iteratedDeriv_comp_neg,Complex.real_smul] using hz

end Cue.StepTable
