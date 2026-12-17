import Cue.DistributionOrder

/-! # Meromorphic families of distributions on an open set

At a pole the regularized value is an actual distribution on the whole
open set. The series converges there and at every nearby point in the
compact-convergence topology. The value at a pole of the unregularized
function is immaterial. -/
noncomputable section
namespace Cue.DistributionGerm
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionStrong
open scoped Topology Distributions CompactConvergenceCLM

variable {Ω : Opens ℝ} {F H : Family Ω} {a z : ℂ} {m : ℕ} {r : ℝ}

def family (F : Family Ω) (z : ℂ) : 𝓓'(Ω, ℂ) := realTests (value F z)

theorem near (h : Chart F a m H r) :
    ∀ᶠ z in 𝓝[≠] a, Regular F z ∧ (∀ φ, value F z φ = F φ z) ∧
      ∀ φ, H φ z = (z-a)^m * value F z φ := by
  let S := {w : ℂ | w ∈ ball a r ∧ w ≠ a ∧ ∀ φ, H φ w = (w-a)^m * F φ w}
  have hs : ∀ᶠ z in 𝓝[≠] a, S ∈ 𝓝 z := by
    have he := eventually_nhdsWithin_iff.mp h.clears
    filter_upwards [self_mem_nhdsWithin,
      (eventually_eventually_nhds.mpr he).filter_mono nhdsWithin_le_nhds,
      (eventually_mem_nhds_iff.mpr (ball_mem_nhds a h.disk.pos)).filter_mono
        nhdsWithin_le_nhds] with z hn hv hb
    change ∀ᶠ w in 𝓝 z, w ∈ S
    filter_upwards [hb,eventually_ne_nhds (show z ≠ a from hn),hv] with w hw hn' he'
    exact ⟨hw,hn',he' hn'⟩
  filter_upwards [hs] with z hz
  obtain ⟨s,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp hz
  let g (w : ℂ) := ((w-a)^m)⁻¹
  have ha : AnalyticOnNhd ℂ g (closedBall z s) := fun _ hw =>
    ((analyticAt_id.sub analyticAt_const).pow _).inv
      (pow_ne_zero m (sub_ne_zero.mpr (hs hw).2.1))
  have hd := (shrink h.disk hp (fun _ hw => ball_subset_closedBall (hs hw).1)).multiply ha
  have he (w : ℂ) (hw : w ∈ closedBall z s) (φ : Tests Ω) :
      g w * H φ w = F φ w := by
    rw [(hs hw).2.2 φ]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr (hs hw).2.1)) _
  have hc : Chart F z 0 (fun φ w => g w * H φ w) s := by
    refine ⟨hd,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hp)] with w hw φ
    simpa only [pow_zero,one_mul] using he w hw φ
  have hv (φ : Tests Ω) := (DistributionOrder.eval hc φ).trans (he z hd.center φ)
  exact ⟨⟨_,_,hc⟩,hv,fun φ => by rw [hv]; exact (hs hd.center).2.2 φ⟩

def Laurent (F : Family Ω) (a : ℂ) (m : ℕ) (L : Dual Ω) :=
  ∃ (ρ : ℝ) (A : ℕ → 𝓓'(Ω, ℂ)), 0 < ρ ∧ A 0 = realTests L ∧
    (m = 0 → realTests L = family F a) ∧
    (m ≠ 0 → realTests L ≠ 0) ∧
    ∀ z ∈ ball a ρ, z ≠ a → Regular F z ∧
      HasSum (fun n => (z-a)^n • A n) ((z-a)^m • family F z)

theorem laurent (h : Chart F a m H r) (hn : m = 0 ∨ ∃ φ, H φ a ≠ 0) :
    Laurent F a m (h.disk.atPoint h.disk.center) := by
  obtain ⟨ρ,hp,hi⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((show ∀ᶠ w in 𝓝 a, w ∈ ball a r from ball_mem_nhds a h.disk.pos).and
      (eventually_nhdsWithin_iff.mp (near h)))
  obtain ⟨Y,A,ha⟩ := expansion h.disk
  have ha0 := ha a (mem_ball_self h.disk.pos)
  have he : A 0 = Y a := by
    have hh := ha0.2
    rw [sub_self] at hh
    have ho : HasSum (fun n : ℕ => (0:ℂ)^n • A n) (A 0) := by
      simpa using hasSum_single (f := fun n : ℕ => (0:ℂ)^n • A n) 0
        (fun n hn => by simp [zero_pow hn])
    exact ho.unique hh
  refine ⟨ρ,A,hp,he.trans ?_,?_,?_,fun z hz hne => ?_⟩
  · ext φ
    exact ha0.1 φ
  · intro hm
    cases hm
    ext φ
    exact (DistributionOrder.eval h (complexify φ)).symm
  · intro hm
    obtain ⟨φ,hφ⟩ := hn.resolve_left hm
    exact separates _ φ hφ
  · obtain ⟨hz',hu⟩ := hi (ball_subset_closedBall hz)
    obtain ⟨hr,_,he'⟩ := hu hne
    have hy : Y z = (z-a)^m • family F z := by
      ext φ
      exact ((ha z hz').1 φ).trans (he' (complexify φ))
    exact ⟨hr,hy ▸ (ha z hz').2⟩

end Cue.DistributionGerm
