import Cue.CompleteRatios
import Cue.NoZeroTrigBound

/-! # Pointwise nonvanishing from the normalized exterior amplitude

The trigonometric multiplier converts the exterior recurrence into the
interior one. After normalization we have a periodic function of growth
strictly below the first nonconstant Fourier mode. -/
noncomputable section
namespace Cue.NoZeroFinal
open Filter Complex EdgeFactors EdgeResidue ResidueParameter PrincipalPart
open LimitFill LimitGrowth LimitPeriodic StepRate NoZeroTrig
open scoped Topology Real

def A (f : Face) (z : ℂ) := T f z * amplitude false f z

theorem at_domain (f : Face) {k : ℂ} (hk : k ∈ domain) : AnalyticAt ℂ (A f) k :=
  (NoZeroTrig.analytic f hk).1.mul (varies false f k hk)

theorem step (f : Face) {k : ℂ} (hk : k ∈ domain) (hp : 0 < k.re) :
    den f k * A f (k-1) = num true f k * A f k := by
  rw [A,A,mul_left_comm _ (T _ _),LimitStrip.recurs f false k hk hp,← mul_assoc,
    NoZeroTrig.sign,mul_assoc]

theorem growth (f : Face) {G : ℂ → ℂ} (hG : PolyBound G) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖G z * fill (A f) z‖ ≤ C*(1+|z.im|)^N * Real.exp (π*|z.im|) := by
  obtain ⟨C,n,hC,h⟩ := hG.mul (LimitGrowth.bound false f)
  obtain ⟨D,hD,g⟩ := NoZeroTrig.bound f
  refine ⟨C*D,n,by positivity,fun z hl hu hi => ?_⟩
  have hz : z ∈ domain := ⟨by linarith,off_axis (by intro he;norm_num [he] at hi)⟩
  rw [equal (at_domain f hz),A,mul_left_comm _ (T _ _),norm_mul]
  exact (mul_le_mul (g z hi) (h z hl hu hi) (norm_nonneg _) (by positivity)).trans
    (by ring_nf;exact le_rfl)

theorem constant (f : Face)
    (hc : ∀ k : ℂ, -1 < k.re → Regular k (fun z => T f z * amplitude false f z))
    : ∃ d : ℂ, ∀ k ∈ domain, VerticalGamma.scale f k * A f k = d := by
  let G := VerticalGamma.scale f
  obtain ⟨⟨ha,C,N,hC,hB⟩,hg⟩ := VerticalGamma.rate f
  have hm : PolyBound G := ⟨C,N,hC,fun z hl hu _ => hB z hl hu⟩
  let F (z : ℂ) := G z * fill (A f) z
  have hx (z : ℂ) (hz : -1 < z.re) : AnalyticAt ℂ F z :=
    (ha _ hz).1.mul (LimitFill.analytic (hc _ hz))
  have hF : AnalyticOnNhd ℂ F pos :=
    fun z hz => hx z (lt_trans (by norm_num) hz)
  have hF' : AnalyticOnNhd ℂ (fun z => F (z+1)) pos := by
    intro z hz
    change 0 < z.re at hz
    exact (hx (z+1) (by simp;linarith)).comp (f := fun z => z+1) (analyticAt_id.add analyticAt_const)
  have hp : ∀ z : ℂ, 0 < z.re → F (z+1) = F z := by
    refine fun z hz => hF'.eqOn_of_preconnected_of_eventuallyEq hF
      (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
      (z₀ := 1+I) (by simp [pos]) ?_ hz
    filter_upwards [continuous_im.continuousAt.eventually_ne (show (1+I).im ≠ 0 by simp),
      (isOpen_lt continuous_const continuous_re).mem_nhds (show 0 < (1+I).re by simp)]
      with w hi hw
    have hh : 0 < w.re := hw
    have hp : 0 < (w+1).re := by simp;linarith
    have hw' : w ∈ domain := ⟨by linarith,off_axis hi⟩
    have hu : w+1 ∈ domain := ⟨by linarith,off_axis (by simpa using hi)⟩
    have hs := step f hu hp
    have hg' := hg _ hp
    rw [add_sub_cancel_right] at hs hg'
    unfold F
    rw [equal (at_domain f hu),equal (at_domain f hw')]
    apply mul_left_cancel₀ (nz f hp)
    rw [mul_left_comm,← hs,← mul_assoc,hg',mul_left_comm,mul_assoc]
  have hC := VerticalExp.constant F hF hp (growth f hm)
  have he : F =ᶠ[𝓝 1] fun _ => F 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by simp)] with z hz using hC z hz
  have hA : AnalyticOnNhd ℂ F {z : ℂ | -1 < z.re} := fun z hz => hx z hz
  have hh := hA.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => F 1)
    (fun _ _ => analyticAt_const) (convex_halfSpace_gt reLm.isLinear _).isPreconnected
    (by simp : (-1:ℝ) < (1:ℂ).re) he
  refine ⟨F 1, fun k hk => ?_⟩
  have hu := hh (show k ∈ {z : ℂ | -1 < z.re} from hk.1)
  unfold F at hu
  rw [equal (at_domain f hk)] at hu
  exact hu

theorem nonzero (f : Face)
    (hc : ∀ k : ℂ, -1 < k.re → Regular k (fun z => T f z * amplitude false f z))
    {k : ℂ} (hk : k ∈ domain) : amplitude false f k ≠ 0 := by
  obtain ⟨_,he⟩ := constant f hc
  obtain ⟨a,ha,hne⟩ := PositiveGerm.exists_ne f
  have hu := (he k hk).trans (he a ha).symm
  intro h
  rw [A,A,h,mul_zero,mul_zero] at hu
  exact mul_ne_zero ((VerticalGamma.rate f).1.1 a ha.1).2
    (mul_ne_zero (NoZeroTrig.analytic f ha).2 hne) hu.symm

end Cue.NoZeroFinal
