import Cue.DistributionDivision
import Cue.DistributionStrong

/-! # Minimal order and the nonzero leading distribution

The quantifier over tests is inside the punctured neighborhood. We
use one disk and one order for the entire open set, independent of the
support of a test. Values at removable singularities are recovered from
the holomorphic chart. -/
noncomputable section
namespace Cue.DistributionOrder
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionDivision DistributionStrong
open scoped Topology Distributions

variable {Ω : Opens ℝ} {F G H : Family Ω} {a z : ℂ} {n m : ℕ} {r : ℝ}

structure Chart (F : Family Ω) (a : ℂ) (m : ℕ) (H : Family Ω) (r : ℝ) : Prop where
  disk : Disk H a r
  clears : ∀ᶠ z in 𝓝[≠] a, ∀ φ, H φ z = (z-a)^m * F φ z

def Admits (F : Family Ω) (a : ℂ) (m : ℕ) := ∃ H r, Chart F a m H r
def Regular (F : Family Ω) (a : ℂ) := Admits F a 0

theorem Chart.cancel (h : Chart F a (m+1) H r) (hz : ∀ φ, H φ a = 0) :
    Chart F a m (lower H a) r := by
  refine ⟨divide h.disk hz,?_⟩
  filter_upwards [h.clears,self_mem_nhdsWithin] with w he hn φ
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show w ≠ a from hn))
  rw [scaled hz,he,pow_succ',mul_assoc]

def Minimal (F : Family Ω) (a : ℂ) (m : ℕ) :=
  Admits F a m ∧ ∀ j, Admits F a j → m ≤ j

theorem minimal (ex : ∃ j, Admits F a j) :
    ∃ m, Minimal F a m ∧ ∃ H r, Chart F a m H r ∧
      (m = 0 ∨ ∃ φ, H φ a ≠ 0) := by
  classical
  let m := Nat.find ex
  have h : Minimal F a m := ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  obtain ⟨H,r,hh⟩ := h.1
  refine ⟨m,h,H,r,hh,?_⟩
  cases hm : m with
  | zero => exact .inl rfl
  | succ n =>
    right
    by_contra! hz
    rw [hm] at hh
    have hle := h.2 n ⟨_,_,hh.cancel hz⟩
    omega

theorem Chart.compare (h : Chart F a m H r) (φ : Tests Ω)
    (hg : AnalyticAt ℂ (G φ) a) (he : ∀ᶠ z in 𝓝[≠] a, G φ z = (z-a)^m * F φ z) :
    H φ a = G φ a := by
  apply ((h.disk.hol φ _ h.disk.center).frequently_eq_iff_eventually_eq hg).mp _
    |>.self_of_nhds
  apply Eventually.frequently
  filter_upwards [h.clears,he] with z hh hz using (hh φ).trans hz.symm

theorem Chart.least (h : Chart F a m H r) (hn : m = 0 ∨ ∃ φ, H φ a ≠ 0) :
    Minimal F a m := by
  refine ⟨⟨_,_,h⟩,fun j hj => ?_⟩
  obtain ⟨G,s,hg⟩ := hj
  rcases hn with hm | ⟨φ,hφ⟩
  · exact hm ▸ Nat.zero_le _
  by_contra! hl
  let Y : Family Ω := fun ψ z => (z-a)^(m-j) * G ψ z
  have ha : AnalyticAt ℂ (Y φ) a :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul (hg.disk.hol _ _ hg.disk.center)
  have he : ∀ᶠ z in 𝓝[≠] a, Y φ z = (z-a)^m * F φ z := by
    filter_upwards [hg.clears] with z hz
    unfold Y
    rw [hz,← mul_assoc,← pow_add,Nat.sub_add_cancel hl.le]
  exact hφ ((h.compare (G := Y) φ ha he).trans (by simp [Y,show m-j ≠ 0 by omega]))

open Classical in
def value (F : Family Ω) (a : ℂ) : Dual Ω :=
  if h : Regular F a then
    let g := Classical.choose_spec h
    let e := Classical.choose_spec g
    e.disk.atPoint e.disk.center
  else 0

theorem eval (h : Chart F a 0 H r) (φ : Tests Ω) : value F a φ = H φ a := by
  have hu : Regular F a := ⟨H,r,h⟩
  rw [value,dif_pos hu]
  exact (Classical.choose_spec (Classical.choose_spec hu)).compare (G := H) φ
    (h.disk.hol φ a h.disk.center) (h.clears.mono fun _ he => he φ)

theorem value_of_analytic (h : Regular F a) (φ : Tests Ω) (ha : AnalyticAt ℂ (F φ) a) :
    value F a φ = F φ a := by
  obtain ⟨H,r,hh⟩ := h
  rw [eval hh]
  exact hh.compare (G := F) φ ha (by simp)

theorem shrink (h : Disk H a r) {s : ℝ} (hs : 0 < s)
    (hi : closedBall z s ⊆ closedBall a r) : Disk H z s := by
  refine ⟨hs,fun φ _ hw => h.hol φ _ (hi hw),fun φ ψ _ hw => h.add φ ψ _ (hi hw),
    fun c φ _ hw => h.scale c φ _ (hi hw),?_⟩
  intro K hK
  obtain ⟨N,C,hC,hu⟩ := h.bound K hK
  exact ⟨N,C,hC,fun φ hp M hM hm _ hw => hu _ hp _ hM hm _ (hi hw)⟩

end Cue.DistributionOrder
