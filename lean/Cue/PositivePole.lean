import Cue.PositiveDiverge

/-! # A nonzero cleared numerator from real-variable growth
If it vanished, division by w−p would extend the original transform
past the convergence barrier. Landau positivity rules this out. -/
noncomputable section
namespace Cue.PositivePole
open MeasureTheory Set Filter EdgeFactors FirstTransfer PositiveDiverge
open EdgeResidue EdgeData Cone
open scoped Topology

variable {b p : ℝ} {f : Face}

theorem nonzero (hb : (b:ℂ) ∈ strip) (hp : root f b = (p:ℂ)) (hl : 1/4 ≤ p)
    (hu : p ≤ 16) (hg : Growth b p)
    (hd : ∀ w : ℂ, p-1/4 < w.re → tailProd f 26 b w ≠ 0) :
    numerator false 26 b (root f b) ≠ 0 := by
  rw [hp]
  intro hn
  let N := numerator false 26 b
  let L := dslope N (p:ℂ)
  let G (w : ℂ) := L w / tailProd f 26 b w
  have he (w : ℂ) : (w-p)*L w = N w := by
    have h := sub_smul_dslope N (p:ℂ) w
    rw [smul_eq_mul,show N p = 0 from hn,sub_zero] at h
    exact h
  apply diverge hg
  refine PositiveMellin.recovery (G := G) hb (d := 16-p+1/4)
    (by linarith) (by linarith) hu ?_ ?_
  · intro w hw
    have ht : AnalyticAt ℂ N w :=
      PositiveStrip.numerator_w hb _ w (by push_cast;linarith)
    have hs : AnalyticAt ℂ L w := by
      by_cases hm : w = (p:ℂ)
      · subst w
        obtain ⟨_,hN⟩ := ht
        exact hN.has_fpower_series_dslope_fslope.analyticAt
      have ha : AnalyticAt ℂ (fun z => N z / (z-p)) w :=
        ht.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hm)
      apply ha.congr
      filter_upwards [eventually_ne_nhds hm] with z hz
      symm
      exact (eq_div_iff (sub_ne_zero.mpr hz)).mpr ((mul_comm _ _).trans (he z))
    exact hs.div ((diff_w f 26 b).analyticAt w) (hd _ (by linarith))
  · intro w hw
    have hw' : w ≠ (p:ℂ) := by
      intro h
      rw [h,Complex.ofReal_re] at hw
      linarith
    have hs := PositiveStrip.shift hb hw 26
    rw [product f,hp,mul_assoc,← show (w-p)*L w = numerator false 26 b w from he w] at hs
    have ht := mul_left_cancel₀ (sub_ne_zero.mpr hw') hs
    exact (div_eq_iff (hd _ (by linarith))).mpr (ht.symm.trans (mul_comm _ _))

theorem pair (hg : Growth (-3/2) (1/2)) :
    numerator false 26 (-3/2) (w₂ (-3/2)) ≠ 0 := by
  have h : numerator false 26 ((-3/2:ℝ):ℂ) (root .pair (-3/2:ℝ)) ≠ 0 := by
    refine nonzero (by norm_num [strip]) (by norm_num [root,w₂]) (by norm_num)
      (by norm_num) hg ?_
    intro w hw
    rw [tailProd]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr ?_)
    · simp only [rest,left,right,w₃,w₄,c,ne_eq,mul_eq_zero]
      push Not
      repeat' constructor
      all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith
    intro j _
    simp only [ind,c,ne_eq,mul_eq_zero]
    push Not
    repeat' constructor
    all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith
  simpa [root] using h

theorem radial (hg : Growth (-3) 4) :
    numerator false 26 (-3) (w₃ (-3)) ≠ 0 := by
  have h : numerator false 26 ((-3:ℝ):ℂ) (root .radial (-3:ℝ)) ≠ 0 := by
    refine nonzero (by norm_num [strip]) (by norm_num [root,w₃]) (by norm_num)
      (by norm_num) hg ?_
    intro w hw
    rw [tailProd]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr ?_)
    · simp only [rest,left,right,w₂,w₄,c,ne_eq,mul_eq_zero]
      push Not
      repeat' constructor
      all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith
    intro j _
    simp only [ind,c,ne_eq,mul_eq_zero]
    push Not
    repeat' constructor
    all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith
  simpa [root] using h

end Cue.PositivePole
