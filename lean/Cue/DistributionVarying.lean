import Cue.DistributionPoles

/-! # Finite analytic combinations of compactly supported tests

The transpose depends on the parameter. Its terms are finite analytic
linear combinations of fixed tests. The same chart therefore evaluates
the varying test at regular points and at the top Laurent coefficient. -/
noncomputable section
namespace Cue.DistributionVarying
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis
open scoped Topology ContDiff Distributions

variable {Ω : Opens ℝ} {F H : Family Ω} {a : ℂ} {m : ℕ} {r : ℝ}

inductive FiniteTest (Ω : Opens ℝ) : (ℂ → Tests Ω) → Prop
  | term {g : ℂ → ℂ} (hg : Differentiable ℂ g) (φ : Tests Ω) :
      FiniteTest Ω (fun z => g z • φ)
  | add {f g} (hf : FiniteTest Ω f) (hg : FiniteTest Ω g) :
      FiniteTest Ω (fun z => f z + g z)

variable {f : ℂ → Tests Ω}

theorem varying (h : Disk H a r) (hf : FiniteTest Ω f) :
    AnalyticAt ℂ (fun z => H (f z) z) a := by
  induction hf with
  | @term g hg φ =>
    apply ((hg.analyticAt a).mul (h.hol φ _ h.center)).congr
    filter_upwards [closedBall_mem_nhds a h.pos] with z hz using (h.scale _ _ z hz).symm
  | add _ _ hi hj =>
    apply (hi.add hj).congr
    filter_upwards [closedBall_mem_nhds a h.pos] with z hz using (h.add _ _ z hz).symm

theorem mero (h : ∀ z, ∃ j, Admits F z j) (hf : FiniteTest Ω f) :
    Meromorphic (fun z => value F z (f z)) := by
  intro z
  obtain ⟨j,H,r,hh⟩ := h z
  refine ⟨j+1,?_⟩
  have ha : AnalyticAt ℂ (fun w => (w-z)*H (f w) w) z :=
    (analyticAt_id.sub analyticAt_const).mul (varying hh.disk hf)
  apply ha.congr
  filter_upwards [eventually_nhdsWithin_iff.mp (near hh)] with w hw
  by_cases he : w = z
  · simp [he]
  · simp only [(hw he).2.2 (f w),smul_eq_mul,pow_succ',mul_assoc]

theorem residual (h : ∀ z, ∃ j, Admits F z j) (hf : FiniteTest Ω f)
    (he : ∀ z : ℂ, 3 < z.re → value F z (f z) = 0) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, value F z (f z) = 0 :=
  Laurent.continueFromHalfPlane (mero h hf) he a

theorem leading (h : ∀ z, ∃ j, Admits F z j) (hf : FiniteTest Ω f)
    (he : ∀ z : ℂ, 3 < z.re → value F z (f z) = 0) (hh : Chart F a m H r) :
    H (f a) a = 0 := by
  have hz : ∀ᶠ z in 𝓝[≠] a, H (f z) z = 0 := by
    filter_upwards [near hh,residual h hf he a] with z hu hv
    rw [hu.2.2,hv,mul_zero]
  exact ((varying hh.disk hf).frequently_zero_iff_eventually_zero.mp hz.frequently).self_of_nhds

theorem regular (h : ∀ z, ∃ j, Admits F z j) (hf : FiniteTest Ω f)
    (he : ∀ z : ℂ, 3 < z.re → value F z (f z) = 0) (ha : Regular F a) :
    value F a (f a) = 0 := by
  obtain ⟨H,r,hh⟩ := ha
  exact (DistributionOrder.eval hh _).trans (leading h hf he hh)

end Cue.DistributionVarying
