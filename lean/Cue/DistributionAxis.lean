import Cue.DistributionGerm
import Cue.WeylStrip

/-! # A single meromorphic family on the positive axis

The enclosing interval is chosen separately for each test. On each
shifted half-plane the numerator is exactly independent of that choice,
even where the common scalar denominator vanishes. -/
noncomputable section
namespace Cue.DistributionAxis
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionGerm
open scoped Topology ContDiff Distributions

def axis : Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩
abbrev Test := Tests axis
abbrev D := Dual axis

theorem enclose {K : Set ℝ} (hc : IsCompact K) (hp : K ⊆ axis) :
    ∃ l r : ℝ, 0 < l ∧ l ≤ r ∧ K ⊆ Ioo l r := by
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
    have hpos : 0 < x := hp hx
    have hxy : x ≤ y := hmin hy
    refine ⟨x/2, y+1, by linarith, by linarith, ?_⟩
    intro z hz
    have h₁ : x ≤ z := hmin hz
    have h₂ : z ≤ y := hmax hz
    exact ⟨by linarith, by linarith⟩
  · exact ⟨1,2,by norm_num,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩

structure Window (φ : Test) where
  l : ℝ
  r : ℝ
  pos : 0 < l
  le : l ≤ r
  incl : tsupport φ ⊆ Ioo l r

def win (φ : Test) : Window φ := Classical.choice (by
  obtain ⟨l,r,hl,hlr,hs⟩ := HalfLine.enclose φ.hasCompactSupport φ.tsupport_subset
  exact ⟨⟨l,r,hl,hlr,hs⟩⟩)

theorem tested (φ : Test) : TestFamily.Test (win φ).l (win φ).r φ :=
  HalfLine.test φ.contDiff (win φ).incl

def M : Family axis := fun φ z =>
  (Bernstein.family (win φ).pos (win φ).le).eval z φ

def num (n : ℕ) : Family axis := fun φ =>
  Distribution.numerator (win φ).l (win φ).r n φ

abbrev den := CommonDen.denom SharpShift.beta

variable {a z : ℂ} {n m : ℕ} {l r : ℝ}

theorem mero (φ : Test) : Meromorphic (M φ) :=
  Bernstein.meromorphic _ _ _ (tested φ)

theorem analytic (φ : Test) (hz : -1 < z.re) : AnalyticAt ℂ (M φ) z :=
  Bernstein.holomorphic _ _ hz _ (tested φ)

theorem compatible (φ : Test) (hl : 0 < l) (hlr : l ≤ r) (hs : tsupport φ ⊆ Ioo l r)
    (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, M φ z = (Bernstein.family hl hlr).eval z φ :=
  HalfLine.compatible _ _ hl hlr φ.contDiff (win φ).incl hs a

theorem fixed (φ : Test) (hl : 0 < l) (hlr : l ≤ r) (hs : tsupport φ ⊆ Ioo l r)
    (hz : 0 < z.re + n) : num n φ z = Distribution.numerator l r n φ z :=
  HalfLine.numerator_eq (win φ).pos (win φ).le hl hlr φ.contDiff (win φ).incl hs _ _ hz

theorem prod (φ : Test) (hz : 0 < z.re + n) (hd : den n z ≠ 0) :
    den n z * M φ z = num n φ z := by
  unfold M num
  rw [Bernstein.evaluate _ _ (tested φ),← Distribution.as_integral _ _ (tested φ)]
  exact CommonDen.formula ShiftIdentity.initial SharpRec.step SharpShift.beta
    (ShiftIdentity.analytic (Bernstein.order (win φ).pos (win φ).le)) SharpRec.entire SharpRec.recurrence _ _ _ hz hd

theorem disk {ρ : ℝ} (hp : 0 < ρ) (hz : ∀ z ∈ closedBall a ρ, 0 < z.re + n) :
    Disk (num n) a ρ := by
  refine ⟨hp,fun φ z hw => Distribution.numerator_analytic (win φ).pos (win φ).le
    (tested φ) (hz _ hw),?_,?_,?_⟩
  · intro φ ψ z hw
    obtain ⟨l,r,hl,hlr,hs⟩ := enclose
      (IsCompact.union φ.hasCompactSupport ψ.hasCompactSupport)
      (union_subset φ.tsupport_subset ψ.tsupport_subset)
    have he := (subset_union_left.trans hs : tsupport φ ⊆ _)
    have he' := (subset_union_right.trans hs : tsupport ψ ⊆ _)
    rw [fixed _ hl hlr ((tsupport_add φ ψ).trans hs) (hz z hw),
      fixed _ hl hlr he (hz z hw),fixed _ hl hlr he' (hz z hw)]
    exact (Distribution.linear _ _ _ (hz z hw)).1 _ _
      (HalfLine.test φ.contDiff he) (HalfLine.test ψ.contDiff he')
  · intro c φ z hw
    obtain ⟨l,r,hl,hlr,hs⟩ := enclose
      (IsCompact.union φ.hasCompactSupport (c • φ).hasCompactSupport)
      (union_subset φ.tsupport_subset (c • φ).tsupport_subset)
    have he := (subset_union_left.trans hs : tsupport φ ⊆ _)
    rw [fixed _ hl hlr (subset_union_right.trans hs) (hz z hw),fixed _ hl hlr he (hz z hw)]
    exact (Distribution.linear _ _ _ (hz z hw)).2 c φ (HalfLine.test φ.contDiff he)
  · intro K hK
    obtain ⟨l,r,hl,hlr,hs⟩ := enclose K.isCompact hK
    obtain ⟨N,C,hC,hu⟩ := Distribution.uniform hl hlr n (isCompact_closedBall _ _) hz
    refine ⟨N,C,hC,fun φ hi B hB hj z hw => ?_⟩
    rw [fixed _ hl hlr (hi.trans hs) (hz z hw)]
    exact hu φ φ.contDiff B hB (fun j h t _ => hj j h t) z hw

end Cue.DistributionAxis
