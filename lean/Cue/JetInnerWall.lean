import Cue.JetInnerMatched
import Cue.WallCut

/-! The radial multiplier at the pair face with the actual angular
partition of the wall. Recombination removes its support parameter. -/
noncomputable section
namespace Cue.JetInnerWall

open Set Filter MeasureTheory Cone Mellin Endpoint JetInnerPair
open scoped Topology ContDiff Real

variable {k : ℂ} {L h a : ℝ}

def amplitude (h : ℝ) (k : ℂ) (a : ℝ) :=
  WallCut.ψ h (γ a) * ((1+9*a^2:ℝ):ℂ)^(-k-3)

def outside (h : ℝ) (k : ℂ) (i : Bool) :=
  K * Models.continued i 1 k (w₂ k) *
    (∫ t : ℝ in -π..π, (1-WallCut.ψ h t) * Chord.chordPower k t)

theorem smooth (h : ℝ) (k : ℂ) : ContDiff ℝ ∞ (amplitude h k) := by
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  refine ((WallCut.smooth_ψ h).comp hγ).mul ?_
  rw [contDiff_iff_contDiffAt]
  intro a
  let f := fun x : ℝ => 1+9*x^2
  have hp : ∀ x, 0 < f x := by intro x; unfold f; positivity
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hl := (Complex.contDiffAt_log (n := ∞)
    (Complex.ofReal_mem_slitPlane.mpr (hp a))).restrict_scalars ℝ
  have hg := hl.comp a (f := fun x => (f x : ℂ))
    (Complex.ofRealCLM.contDiff.comp hf).contDiffAt
  exact (hg.mul (contDiffAt_const (c := -k-3))).cexp.congr_of_eventuallyEq
    (Eventually.of_forall fun x => Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (hp x).ne') _)

theorem cutoff (hl : 0 < L) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ a : ℝ, L ≤ a → WallCut.ψ h (γ a) = 0 := by
  have h₁ : 0 < 18*L^2/(1+9*L^2) := by positivity
  filter_upwards [Ioc_mem_nhdsGT h₁] with h hh
  intro a ha
  have hp := hl.trans_le ha
  rw [WallCut.ψ]
  apply Complex.ofReal_eq_zero.mpr
  apply WallCut.zero hh.1
  rw [WallCut.chord,PairChart.unit_exp,mul_comm (γ a:ℂ),Cone.chord a hp.le,
    div_pow,Real.sq_sqrt (by positivity)]
  have hh' : h*(1+9*L^2) ≤ 18*L^2 := (le_div_iff₀ (by positivity)).mp hh.2
  have hm := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 1+9*a^2 by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < 1+9*L^2 by positivity)
  nlinarith [sq_le_sq₀ hl.le hp.le |>.mpr ha]

theorem collapse (k : ℂ) (he : ∀ a : ℝ, L ≤ a → WallCut.ψ h (γ a) = 0) :
    (∫ a in Ioi 0, WallCut.ψ h (γ a) * Chord.coneDensity k a) =
      12*(6:ℂ)^(2*k+4) * (∫ a in Ioo 0 L, (a:ℂ)^(2*k+4) * amplitude h k a) := by
  let F := fun a : ℝ => WallCut.ψ h (γ a) * Chord.coneDensity k a
  have ht : (∫ a in Ioi 0, F a) = ∫ a in Ioo 0 L, F a := by
    have hs : (∫ a in Ioi 0, (Ioo 0 L).indicator F a) = ∫ a in Ioo 0 L, F a := by
      rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    rw [← hs]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    by_cases hm : x < L
    · exact (indicator_of_mem (show x ∈ Ioo 0 L from ⟨hx,hm⟩) F).symm
    rw [indicator_of_notMem (show x ∉ Ioo 0 L from fun hx' => hm hx'.2)]
    simp [F,he x (le_of_not_gt hm)]
  rw [ht,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a _
  unfold F Chord.coneDensity amplitude
  ring

theorem normalize (i : Bool) (hk : -1 < k.re)
    (he : ∀ a : ℝ, L ≤ a → WallCut.ψ h (γ a) = 0) :
    (4:ℂ)^w₂ k * D k * value (amplitude h k) L k (Models.continued i 6 k (w₂ k)) +
      outside h k i = pairFactor k * Models.J i (w₂ k) k := by
  rw [← Models.pair_eq i hk (WallCut.smooth_ψ h).continuous (WallCut.even h),
    Models.pair,collapse k he]
  unfold value outside
  simp only [Models.continued,transverseScale,Complex.ofReal_ofNat,
    Complex.ofReal_one,Complex.one_cpow]
  linear_combination transverse k * Models.J i (w₂ k) k *
    (∫ a in Ioo 0 L, (a:ℂ)^(2*k+4) * amplitude h k a) * match_constants k

end Cue.JetInnerWall
