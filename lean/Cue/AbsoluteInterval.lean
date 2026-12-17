import Cue.AbsolutePhysical

/-! # Exterior coefficients from the unweighted moment on any finite interval

Any two locally integrable representatives on the open half-line that
agree with the same moment near zero and vanish near infinity differ by
a function with entire Mellin transform. In particular the sharp interval
(0,R] works for every R > 0, with no smooth cutoff in the statement. -/
noncomputable section
namespace Cue.AbsoluteInterval
open Complex Filter Set MeasureTheory Asymptotics Cone ResidueWindow Endpoint EdgeFactors
open WeylCutoff ResiduePhysical CompleteAbsolute ExteriorMellin
open scoped Topology

def moment (k : ℂ) (t : ℝ) := Physical.original k (1+t)

structure Localized (k : ℂ) (g : ℝ → ℂ) : Prop where
  locally : LocallyIntegrableOn g (Ioi 0)
  compact : ∀ᶠ t in atTop, g t = 0
  near : g =ᶠ[𝓝[>] 0] moment k

variable {g h : ℝ → ℂ} {k a p w : ℂ} {R : ℝ} {f : Face}

theorem moment_continuous (k : ℂ) : ContinuousOn (moment k) (Ioi 0) := by
  intro t ht
  have hp : 1 < 1+t := lt_add_of_pos_right 1 ht
  exact ((FirstWeight.continuous hp k).comp
    (f := fun t => 1+t) (by fun_prop)).continuousWithinAt

theorem weighted (k : ℂ) {u : ℝ → ℂ} (hc : ContinuousOn u (Ioi 0))
    (ht : ∀ᶠ t in atTop, u t = 0) (hu : u =ᶠ[𝓝[>] 0] fun _ => 1) :
    Localized k (fun t => u t * moment k t) := by
  refine ⟨(hc.mul (moment_continuous k)).locallyIntegrableOn measurableSet_Ioi,?_,?_⟩
  · filter_upwards [ht] with t he
    rw [he,zero_mul]
  filter_upwards [hu] with t he
  rw [he,one_mul]

theorem cutoff (k : ℂ) : Localized k (physical false χ k) := by
  have h := weighted k smooth.continuous.continuousOn
    ((eventually_ge_atTop (1/2:ℝ)).mono fun _ ht => away ht)
      (WeylCutoff.near.filter_mono nhdsWithin_le_nhds)
  rw [show physical false χ k = fun t => χ t * moment k t by
    funext t
    simp [ResiduePhysical.physical,Strip.physical,sign,moment]]
  exact h

def restricted (R : ℝ) (k : ℂ) := (Ioc 0 R).indicator (moment k)

theorem sharp (k : ℂ) (hr : 0 < R) : Localized k (restricted R k) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hl : LocallyIntegrableOn (moment k) (Ioi 0) :=
      (moment_continuous k).locallyIntegrableOn measurableSet_Ioi
    obtain ⟨U,hU,hi⟩ := hl t ht
    exact ⟨U,hU,hi.indicator measurableSet_Ioc⟩
  · filter_upwards [eventually_gt_atTop R] with t ht
    exact indicator_of_notMem (show t ∉ Ioc (0:ℝ) R from fun hx => ht.not_ge hx.2) _
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with t ht hu
  exact indicator_of_mem (show t ∈ Ioc (0:ℝ) R from ⟨ht,le_of_lt hu⟩) _

theorem difference (hg : Localized k g) (hh : Localized k h) (b : ℝ) :
    Tail b (fun t => h t - g t) := by
  refine ⟨hh.locally.sub hg.locally,?_,IsBigO.of_bound 0 ?_⟩
  · filter_upwards [hg.compact,hh.compact] with t hx hy
    rw [hx,hy,sub_self]
  filter_upwards [hg.near,hh.near] with t hx hy
  rw [hx,hy,sub_self,norm_zero,zero_mul]

theorem correction (hg : Localized k g) (hh : Localized k h) (w : ℂ) :
    MellinConvergent (fun t => h t - g t) w ∧
      AnalyticAt ℂ (mellin (fun t => h t - g t)) w := by
  have ht := difference hg hh (w.re-1)
  have hw : w ∈ region (w.re-1) := sub_one_lt w.re
  exact ⟨ht.converges hw,ht.analytic hw⟩

theorem replace (hg : Localized k g) (hh : Localized k h) (he : HasMellin g w a) :
    HasMellin h w (a + mellin (fun t => h t - g t) w) := by
  have hi := (correction hg hh w).1
  have hv := ExteriorMellin.add he (show
    HasMellin (fun t => h t - g t) w (mellin (fun t => h t - g t) w) from ⟨hi,rfl⟩)
  rwa [show (fun t => g t + (h t - g t)) = h by funext;ring] at hv

def Coefficient (g : ℝ → ℂ) (p a : ℂ) : Prop :=
  ∃ (F : ℂ → ℂ) (b : ℝ), Meromorphic F ∧ (∀ w : ℂ, b < w.re → HasMellin g w (F w)) ∧
    HasResidue F p a

theorem transfer (hg : Localized k g) (hh : Localized k h) (hx : Coefficient g p a) :
    Coefficient h p a := by
  obtain ⟨F,b,hm,he,hr⟩ := hx
  refine ⟨fun w => F w + mellin (fun t => h t - g t) w,b,
    fun w => (hm w).add (correction hg hh w).2.meromorphicAt,
    fun w hw => replace hg hh (he w hw),?_⟩
  simpa only [add_zero] using hr.add (zero_residue (correction hg hh p).2)

theorem independent (hk : Nonresonant k) (hg : Localized k g) :
    Coefficient g (root f k) a ↔ a = exterior f k := by
  rw [← AbsolutePhysical.characterize hk]
  exact ⟨transfer hg (cutoff k),transfer (cutoff k) hg⟩

def Raw (R : ℝ) (k w a : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1) * Physical.original k (1+t)) (Ioc 0 R) ∧
  (∫ t : ℝ in Ioc 0 R, (t:ℂ)^(w-1) * Physical.original k (1+t)) = a

theorem raw : HasMellin (restricted R k) w a ↔ Raw R k w a := by
  unfold HasMellin Raw restricted
  simp_rw [MellinConvergent,mellin,← indicator_smul,smul_eq_mul,IntegrableOn,
    integrable_indicator_iff measurableSet_Ioc,IntegrableOn,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,moment]

theorem characterize (hr : 0 < R) (hk : Nonresonant k) :
    (∃ (F : ℂ → ℂ) (b : ℝ), Meromorphic F ∧
      (∀ w : ℂ, b < w.re → Raw R k w (F w)) ∧ HasResidue F (root f k) a) ↔
        a = exterior f k := by
  simpa only [Coefficient,raw] using
    (independent (f := f) (a := a) hk (sharp k hr))

theorem all_three (hr : 0 < R) (hk : Nonresonant k) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ w : ℂ, edge k < w.re → Raw R k w (F w)) ∧
      HasResidue F (w₄ k) (Mellin.firstExterior k) ∧
      HasResidue F (w₃ k) (AbsoluteSecond.secondExterior k) ∧
      HasResidue F (w₂ k) (thirdExterior k) := by
  obtain ⟨F,hm,he,h₄,h₃,h₂⟩ := ExteriorFinal.mellin hk
  let H := mellin (fun t => restricted R k t - physical false χ k t)
  have ha (z : ℂ) : AnalyticAt ℂ H z := (correction (cutoff k) (sharp k hr) z).2
  refine ⟨fun z => F z + H z,fun z => (hm z).add (ha z).meromorphicAt,
    fun w hw => raw.mp (replace (cutoff k) (sharp k hr) (he w hw)),?_,?_,?_⟩
  · simpa only [add_zero] using h₄.add (zero_residue (ha _))
  · simpa only [add_zero] using h₃.add (zero_residue (ha _))
  · simpa only [add_zero] using h₂.add (zero_residue (ha _))

end Cue.AbsoluteInterval
