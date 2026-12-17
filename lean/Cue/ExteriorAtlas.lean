import Cue.ExteriorAverage

/-! # Meromorphic gluing without any exclusion on k

Use one representative at each w. On the overlap of two half-planes
the cross-products agree by analytic continuation from the right.
The identity also compares circles centered on different moving roots. -/
noncomputable section
namespace Cue.ExteriorAtlas
open Complex Filter Set EdgeFactors ExteriorMonic ExteriorCircle ExteriorAverage
open ResidueWindow ResiduePhysical WeylCutoff
open scoped Topology
variable {f g : Face} {k w : ℂ} {R S : ℝ} {n m : ℕ}

theorem covers (k w : ℂ) : ∃ m : ℕ, w ∈ window k m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (threshold k - w.re)
  exact ⟨m,show threshold k-m < w.re by linarith⟩

theorem mono (hm : m ≤ n) : window k m ⊆ window k n := by
  intro z hz
  exact lt_of_le_of_lt (sub_le_sub_left (Nat.cast_le.mpr hm) (threshold k)) hz

theorem contains (n : ℕ) (hw : threshold k+1 < w.re) : w ∈ window k n :=
  show threshold k-n < w.re by linarith [Nat.cast_nonneg (α := ℝ) n]

theorem cross (hf : Disc f k R) (hg : Disc g k S) (hm : m ≤ n) (hw : w ∈ window k m) :
    N f k R m w * D (n+1) k w = N g k S n w * D (m+1) k w := by
  let U := window k m
  have h₁ : AnalyticOnNhd ℂ (fun z => N f k R m z * D (n+1) k z) U :=
    fun z hz => (analytic hf hz).mul ((entire (n+1) k).analyticAt z)
  have h₂ : AnalyticOnNhd ℂ (fun z => N g k S n z * D (m+1) k z) U :=
    fun z hz => (analytic hg (mono hm hz)).mul ((entire (m+1) k).analyticAt z)
  let a : ℂ := ↑(threshold k+2)
  have ha : threshold k+1 < a.re := by simp only [a,ofReal_re];linarith
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (connected_region _) (contains m ha) ?_ hw
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ha] with z hz
  rw [high hf hz,high hg hz]
  ring

open Classical in
def depth (k w : ℂ) := Nat.find (covers k w)

theorem minimal (k w : ℂ) : w ∈ window k (depth k w) ∧
    ∀ m, w ∈ window k m → depth k w ≤ m := by
  classical
  exact ⟨Nat.find_spec (covers k w),fun _ h => Nat.find_min' (covers k w) h⟩

def radius (k : ℂ) := (exists_disc .triple k).choose

theorem good (k : ℂ) : Disc .triple k (radius k) := (exists_disc .triple k).choose_spec

def F (k w : ℂ) := N .triple k (radius k) (depth k w) w / D (depth k w+1) k w

theorem initial (hw : threshold k+1 < w.re) : F k w = mellin (physical false χ k) w := by
  have ha : ExteriorMellin.edge k < w.re :=
    (ExteriorMellin.high k).trans ((lt_add_one _).trans hw)
  rw [F,high (good k) hw,mul_div_cancel_left₀ _ (high_ne _ ha)]

theorem finitely (n : ℕ) (k w : ℂ) :
    ∀ᶠ z in 𝓝[≠] w, ∀ m ≤ n, D (m+1) k z ≠ 0 := by
  induction n with
  | zero =>
    filter_upwards [punctured 1 k w] with z hz m hm
    simpa only [Nat.eq_zero_of_le_zero hm] using hz
  | succ n ih =>
    filter_upwards [ih,punctured (n+1+1) k w] with z hz hu m hm
    rcases Nat.eq_or_lt_of_le hm with h|h
    · subst m;exact hu
    exact hz m (Nat.le_of_lt_succ h)

theorem germ (h : Disc f k R) (hw : w ∈ window k n) :
    ∀ᶠ z in 𝓝[≠] w, F k z = N f k R n z / D (n+1) k z := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((open_region _).mem_nhds hw),
    finitely n k w] with z hz hd
  obtain ⟨he,hm⟩ := minimal k z
  have hmn := hm n hz
  rw [F,div_eq_div_iff (hd _ hmn) (hd _ le_rfl)]
  exact cross (good k) h hmn he

theorem meromorphic (k : ℂ) : Meromorphic (F k) := by
  intro w
  obtain ⟨n,hw⟩ := covers k w
  apply ((analytic (good k) hw).meromorphicAt.div
    ((entire (n+1) k).analyticAt w).meromorphicAt).congr
  exact (germ (good k) hw).mono fun _ he => he.symm

theorem cleared (h : Disc f k R) (hw : w ∈ window k n) :
    ∀ᶠ z in 𝓝[≠] w, D (n+1) k z * F k z = N f k R n z := by
  filter_upwards [germ h hw,punctured (n+1) k w] with z he hn
  rw [he,mul_div_cancel₀ _ hn]

end Cue.ExteriorAtlas
