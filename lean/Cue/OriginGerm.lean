import Cue.OriginIdentity
import Cue.OriginEuler

/-! # The holomorphic germ at s = 0 and its Euler equation

The extension is joint on the full product of the physical parameter
half-plane and the open complex disk of radius 1/9. Its equation is
proved as an identity on the disk, including the center. -/
noncomputable section
namespace Cue.OriginGerm
open Complex Filter Set Metric OriginIdentity OriginEuler AnglePhysical
open scoped Topology

variable {k z : ℂ} {s : ℝ}

theorem regular (k : ℂ) (hz : ‖z‖ < 1/9) : AnalyticAt ℂ (extension k) z :=
  analyticAt_const.mul (OriginSeries.square k hz)

theorem on_real (k : ℂ) (hs : s ∈ Ioo (0:ℝ) (1/9)) : L k (extension k) s = 0 := by
  have ha := regular k (z := s) (by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hs.2)
  have he : (fun t : ℝ => extension k t) =ᶠ[𝓝 s] actual k := by
    filter_upwards [isOpen_Ioo.eventually_mem hs] with t ht
    rw [extension,normalized k ht.1.le ht.2,actual]
  rw [ordinary k ha]
  simp only [← OriginTaylor.jet ha,he.iteratedDeriv_eq]
  exact InteriorEquation.extended ⟨hs.1,by linarith [hs.2],hs.2.ne⟩ k

theorem equation (k : ℂ) (hz : ‖z‖ < 1/9) : L k (extension k) z = 0 := by
  have ha : AnalyticOnNhd ℂ (L k (extension k)) (ball 0 (1/9)) :=
    fun w hw => analytic k (regular k (by simpa [mem_ball] using hw))
  apply OriginEuler.unique (g := fun _ => 0) (by norm_num) ha (fun _ _ => analyticAt_const) (fun _ => on_real k)
  simpa [mem_ball] using hz

theorem zero (k : ℂ) : L k (extension k) 0 = 0 := equation k (by norm_num)

theorem agrees (hk : -1 < k.re) (hs : s ∈ Ico (0:ℝ) (1/9)) :
    MeasureTheory.IntegrableOn
      (fun a => (WeylAE.B s a:ℂ)^k * WeylAE.D a) Torus.cube ∧
    extension k s = Physical.original k s :=
  ⟨AnglePhysical.integrable (interior hs.1 (by linarith [hs.2]) hs.2.ne) hk,
    OriginIdentity.original hk hs.1 hs.2⟩

theorem unique_extension (hk : -1 < k.re) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 (1/9)))
    (he : ∀ t ∈ Ioo (0:ℝ) (1/9), f t = Physical.original k t) :
    EqOn f (extension k) (ball 0 (1/9)) :=
  unique (by norm_num) hf (fun w hw => regular k (by simpa [mem_ball] using hw))
    (fun t ht => (he t ht).trans (OriginIdentity.original hk ht.1.le ht.2).symm)

theorem disk :
    ∃ G : ℂ → ℂ → ℂ,
      (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
        AnalyticAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (k,z)) ∧
      (∀ k : ℂ, -1 < k.re → ∀ s ∈ Ico (0:ℝ) (1/9), G k s = Physical.original k s) ∧
      (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
        ∑ j ∈ Finset.range 7, Gauge.q k j z * (theta^[j] (G k)) z = 0) :=
  ⟨extension,fun _ _ hk hz => holomorphic hk hz,
    fun _ hk _ hs => (agrees hk hs).2,fun k _ _ hz => equation k hz⟩

end Cue.OriginGerm
