import Cue.DistributionEquation

/-! # Distribution-valued holomorphy and uniqueness

For uniqueness we impose only a common disk with weakly analytic
regularization on the competing distribution family. The conclusion
holds on one punctured neighborhood simultaneously for all tests. -/
noncomputable section
namespace Cue.DistributionUnique
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionGerm
open scoped Topology Distributions CompactConvergenceCLM

variable {Ω : Opens ℝ} {F : Family Ω} {a : ℂ} {Y Z : ℂ → 𝓓'(Ω, ℂ)}

def HolomorphicAt (Y : ℂ → 𝓓'(Ω, ℂ)) (a : ℂ) :=
  ∃ (r : ℝ) (A : ℕ → 𝓓'(Ω, ℂ)), 0 < r ∧ A 0 = Y a ∧
    ∀ z ∈ ball a r, HasSum (fun n => (z-a)^n • A n) (Y z)

theorem holomorphic (h : Regular F a) : HolomorphicAt (family F) a := by
  obtain ⟨H,r,hh⟩ := h
  obtain ⟨ρ,A,hp,ha,he,_,hs⟩ := laurent hh (.inl rfl)
  have heq := ha.trans (he rfl)
  refine ⟨ρ,A,hp,heq,fun z hz => ?_⟩
  by_cases hn : z = a
  · subst z
    rw [sub_self,← heq]
    simpa using hasSum_single (f := fun n : ℕ => (0:ℂ)^n • A n) 0
      (fun n hn => by simp [zero_pow hn])
  · simpa only [pow_zero,one_smul] using (hs z hz hn).2

def Weak (Y : ℂ → 𝓓'(Ω, ℂ)) :=
  ∀ a : ℂ, ∃ (m : ℕ) (r : ℝ) (L : ℂ → 𝓓'(Ω, ℂ)), 0 < r ∧
    (∀ φ, AnalyticOnNhd ℂ (fun z => L z φ) (ball a r)) ∧
    ∀ᶠ z in 𝓝[≠] a, L z = (z-a)^m • Y z

theorem weak (h : ∀ z, ∃ j, Admits F z j) : Weak (family F) := by
  intro a
  obtain ⟨m,H,r,hh⟩ := h a
  obtain ⟨L,A,hL⟩ := DistributionStrong.expansion hh.disk
  refine ⟨m,r,L,hh.disk.pos,fun φ z hz => ?_,?_⟩
  · apply (hh.disk.hol (complexify φ) z (ball_subset_closedBall hz)).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using ((hL w hw).1 φ).symm
  · filter_upwards [near hh,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hh.disk.pos)]
      with z hz hs
    ext φ
    exact ((hL z hs).1 φ).trans (hz.2.2 (complexify φ))

theorem scalar (h : Weak Y) (φ : 𝓓(Ω, ℝ)) : Meromorphic (fun z => Y z φ) := by
  intro a
  obtain ⟨m,r,L,hp,ha,he⟩ := h a
  refine ⟨m+1,?_⟩
  have hh : AnalyticAt ℂ (fun z => (z-a)*L z φ) a :=
    (analyticAt_id.sub analyticAt_const).mul (ha φ _ (mem_ball_self hp))
  apply hh.congr
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  by_cases hn : z = a
  · simp [hn]
  · simp only [hz hn,UniformConvergenceCLM.smul_apply,smul_eq_mul,pow_succ',mul_assoc]

theorem unique (hY : Weak Y) (hZ : Weak Z)
    (he : ∀ z : ℂ, 3 < z.re → Y z = Z z) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, Y z = Z z := by
  obtain ⟨m,r,A,hr,hA,hu⟩ := hY a
  obtain ⟨n,s,B,hs,hB,hv⟩ := hZ a
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  have hmul (z : ℂ) (φ : 𝓓(Ω, ℝ)) (hz : z ∈ ball a t) :
      (z-a)^n * A z φ = (z-a)^m * B z φ := by
    have hx := Laurent.continueFromHalfPlane
      (f := fun z => Y z φ - Z z φ) (fun z => (scalar hY φ z).sub (scalar hZ φ z))
      (fun z hz => by simp only [he z hz,sub_self]) a
    have ha : AnalyticOnNhd ℂ (fun w => (w-a)^n * A w φ) (ball a t) :=
      fun w hw => ((analyticAt_id.sub analyticAt_const).pow _).mul
        (hA φ w (ball_subset_ball (min_le_left _ _) hw))
    have hb : AnalyticOnNhd ℂ (fun w => (w-a)^m * B w φ) (ball a t) :=
      fun w hw => ((analyticAt_id.sub analyticAt_const).pow _).mul
        (hB φ w (ball_subset_ball (min_le_right _ _) hw))
    refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected
      (mem_ball_self ht) ?_ hz
    apply ((ha a (mem_ball_self ht)).frequently_eq_iff_eventually_eq
      (hb a (mem_ball_self ht))).mp
    apply Eventually.frequently
    filter_upwards [hu,hv,hx] with w h₁ h₂ h₃
    simp only [h₁,h₂,UniformConvergenceCLM.smul_apply,smul_eq_mul,sub_eq_zero.mp h₃]
    ring
  filter_upwards [hu,hv,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a ht)]
    with z h₁ h₂ hn hz
  ext φ
  have hh := hmul z φ hz
  simp only [h₁,h₂,UniformConvergenceCLM.smul_apply,smul_eq_mul] at hh
  rw [mul_left_comm ((z-a)^m)] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hn))
    (mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hn)) hh)

end Cue.DistributionUnique
