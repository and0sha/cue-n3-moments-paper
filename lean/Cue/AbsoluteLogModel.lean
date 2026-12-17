import Cue.AbsoluteLog

/-! # Mellin transforms of the logarithmic model and the physical remainder -/
noncomputable section
namespace Cue.AbsoluteLogModel
open Complex Filter Set MeasureTheory Asymptotics ResidueWindow Frobenius
open ResiduePhysical WeylCutoff
open scoped Topology

def base (p : ℂ) (t : ℝ) := (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(-p)) t
def model (p d L : ℂ) (t : ℝ) :=
  (-d) * (Real.log t • base p t) + L * base p t
def remainder (k p d L : ℂ) (t : ℝ) := physical false χ k t - model p d L t

variable {p d L k w : ℂ}

theorem tail (p : ℂ) : Tail p.re (base p) := by
  have h : base p = mode p (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [base,mode,hx]
  refine ⟨by rw [h];exact ExteriorGerm.mode_local p contDiff_const,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun e => hx.not_ge e.2) _
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hx'
  have hu : x ∈ Ioc (0:ℝ) 1 := ⟨hx,(show x < 1 from hx').le⟩
  rw [base,indicator_of_mem hu,norm_cpow_eq_rpow_re_of_pos hu.1,neg_re,
    Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),one_mul]

theorem power (hw : p.re < w.re) : HasMellin (base p) w (1/(w-p)) :=
  hasMellin_cpow_Ioc (-p) (by rw [neg_re];linarith)

theorem derivative (hw : p.re < w.re) :
    HasMellin (fun t => Real.log t • base p t) w (-1/(w-p)^2) := by
  have h := tail p
  obtain ⟨hc,hd⟩ := mellin_hasDerivAt_of_isBigO_rpow h.locally (h.top (w.re+1))
    (lt_add_one _) h.decay hw
  have hn : w-p ≠ 0 := sub_ne_zero.mpr (by intro e;rw [e] at hw;exact lt_irrefl _ hw)
  have he : HasDerivAt (mellin (base p)) (-1/(w-p)^2) w := by
    apply (((hasDerivAt_id' w).sub_const p).inv hn).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with z hz
    rw [(power (p := p) (w := z) hz).2,one_div]
    rfl
  exact ⟨hc,hd.unique he⟩

theorem transform (hw : p.re < w.re) (d L : ℂ) :
    HasMellin (model p d L) w (d/(w-p)^2 + L/(w-p)) := by
  have h₁ := hasMellin_const_smul (derivative hw).1 (-d)
  have h₂ := hasMellin_const_smul (power hw).1 L
  rw [(derivative hw).2] at h₁
  rw [(power hw).2] at h₂
  have h := ExteriorMellin.add h₁ h₂
  simp only [smul_eq_mul] at h
  convert h using 1
  ring

theorem locally (p d L : ℂ) : LocallyIntegrableOn (model p d L) (Ioi 0) := by
  have h := (tail p).locally
  have hc : ContinuousOn (fun t => ((Real.log t:ℝ):ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn (continuousOn_id.log (fun t ht =>
      (show 0 < t from ht).ne'))
  have h₁ := (h.continuousOn_mul hc isOpen_Ioi.isLocallyClosed).continuousOn_mul
    (continuousOn_const (c := -d)) isOpen_Ioi.isLocallyClosed
  unfold model
  simp only [real_smul]
  exact h₁.add (h.continuousOn_mul continuousOn_const isOpen_Ioi.isLocallyClosed)

theorem error {C : ℝ} (he : ∀ᶠ t : ℝ in 𝓝[>] 0,
    ‖(t:ℂ)^p * Physical.original k (1+t) - (d*((-Real.log t:ℝ):ℂ) + L)‖ ≤
       C*t^(1/8:ℝ)) : Tail (p.re-1/8) (remainder k p d L) := by
  have hc : ContinuousOn (fun t : ℝ => Physical.original k (1+sign false*t)) (Ioi 0) := by
    intro t ht
    have hp : 1 < 1+sign false*t := by simpa [sign] using (show 0 < t from ht)
    exact ((FirstWeight.continuous hp k).comp
      (f := fun t => 1+sign false*t) (by fun_prop)).continuousWithinAt
  refine ⟨((smooth.continuous.continuousOn.mul hc).locallyIntegrableOn
    measurableSet_Ioi).sub (locally p d L),?_,?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp [remainder,model,base,physical,Strip.physical,away (show 1/2 ≤ x by linarith),
      indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun e => hx.not_ge e.2)]
  refine IsBigO.of_bound C ?_
  filter_upwards [he,self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hp hχ hu
  have ht : x ∈ Ioc (0:ℝ) 1 := ⟨hp,(show x < 1 from hu).le⟩
  have h : remainder k p d L x = (x:ℂ)^(-p) *
      ((x:ℂ)^p * Physical.original k (1+x) - (d*((-Real.log x:ℝ):ℂ) + L)) := by
    simp only [remainder,model,base,indicator_of_mem ht,physical,Strip.physical,
      sign,Bool.false_eq_true,if_false,one_mul,hχ,real_smul,ofReal_neg]
    rw [mul_sub,← mul_assoc ((x:ℂ)^(-p)) ((x:ℂ)^p),← cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),neg_add_cancel,
      cpow_zero]
    ring
  rw [h,norm_mul,norm_cpow_eq_rpow_re_of_pos ht.1,neg_re,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),show -(p.re-1/8) = -p.re+1/8 by ring,
    Real.rpow_add ht.1,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ht.1.le _)

end Cue.AbsoluteLogModel
