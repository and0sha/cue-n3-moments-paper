import Cue.ExteriorMeeting

/-! # The merged pole at w = 4 for k = -13/4 is simple

The moment has a more singular term at 19/4. Subtract both powers
in the original variable and continue the absolutely integrable error. -/
noncomputable section
namespace Cue.ExteriorMerged
open Complex MeasureTheory Filter Set Asymptotics AbsoluteInterval ExteriorMeeting
open ResidueWindow AbsoluteLogModel Endpoint
open scoped Topology

variable {R : ℝ} {w : ℂ}

def model (t : ℝ) := A * base (19/4) t + L * base 4 t
def rem (R t : ℝ) := restricted R κ t - model t
def H (R : ℝ) (w : ℂ) := A/(w-19/4) + L/(w-4) + mellin (rem R) w

theorem error (hr : 0 < R) : Tail (4-1/16) (rem R) := by
  have hm : LocallyIntegrableOn model (Ioi 0) :=
    ((tail (19/4)).locally.continuousOn_mul (continuousOn_const (c := A))
      isOpen_Ioi.isLocallyClosed).add
      ((tail 4).locally.continuousOn_mul (continuousOn_const (c := L)) isOpen_Ioi.isLocallyClosed)
  refine ⟨(sharp κ hr).locally.sub hm,?_,IsBigO.of_bound 1 ?_⟩
  · filter_upwards [(sharp κ hr).compact,(tail (19/4)).compact,(tail 4).compact] with t ht ha hb
    simp only [rem,model,ht,ha,hb,mul_zero,add_zero,sub_zero]
  filter_upwards [actual.2.2,self_mem_nhdsWithin,(sharp κ hr).near,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t hx ht he hu
  have hi : t ∈ Ioc (0:ℝ) 1 := ⟨ht,(show t < 1 from hu).le⟩
  have h : rem R t = (t:ℂ)^(-(4:ℂ)) * ((t:ℂ)^((4:ℕ)) * Physical.original κ (1+t) -
      ((t:ℂ)^(-3/4:ℂ) * A + L)) := by
    simp only [rem,he,moment,model,base,indicator_of_mem hi]
    rw [mul_sub,← mul_assoc,← cpow_ofNat,← cpow_add _ _ (ofReal_ne_zero.mpr hi.1.ne'),
      neg_add_cancel,cpow_zero,one_mul,mul_add,← mul_assoc,
      ← cpow_add _ _ (ofReal_ne_zero.mpr hi.1.ne'),show -(4:ℂ)+(-3/4) = -(19/4) by ring]
    ring
  rw [h,norm_mul,norm_cpow_eq_rpow_re_of_pos hi.1,
    Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _),one_mul,
    show -(4-1/16:ℝ) = -4+1/16 by ring,Real.rpow_add hi.1]
  norm_num at hx ⊢
  exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (pow_nonneg hi.1.le _))

theorem agreement (hr : 0 < R) (hw : 19/4 < w.re) : Raw R κ w (H R w) := by
  have h₁ := power (w := w) (p := 19/4) (by norm_num;linarith)
  have h₂ := power (w := w) (p := 4) (by norm_num;linarith)
  have ha := hasMellin_const_smul h₁.1 A
  have hb := hasMellin_const_smul h₂.1 L
  rw [h₁.2] at ha
  rw [h₂.2] at hb
  have hi : HasMellin (rem R) w (mellin (rem R) w) :=
    ⟨(error hr).converges (show w ∈ region (4-1/16) from by change 4-1/16 < w.re;linarith),rfl⟩
  have he := ExteriorMellin.add (ExteriorMellin.add ha hb) hi
  simp only [smul_eq_mul,mul_one_div] at he
  rw [show (fun t => A * base (19/4) t + L * base 4 t + rem R t) = restricted R κ by
    funext t;unfold rem model;ring] at he
  exact AbsoluteInterval.raw.mp he

theorem germ (hr : 0 < R) : H R =ᶠ[𝓝[≠] (4:ℂ)] ExteriorRaw.raw R κ := by
  have hm : MeromorphicOn (H R) (region (4-1/16)) := by
    intro z hz
    have ha (v : ℂ) : AnalyticAt ℂ (fun z => z-v) z := analyticAt_id.sub analyticAt_const
    exact ((analyticAt_const.meromorphicAt.div (ha _).meromorphicAt).add
      (analyticAt_const.meromorphicAt.div (ha _).meromorphicAt)).add ((error hr).analytic hz).meromorphicAt
  let b := max (19/4) (ExteriorCircle.threshold κ+1)
  let z : ℂ := ↑(b+1)
  have hz : b < z.re := lt_add_one _
  have hin : z ∈ region (4-1/16) := by
    change 4-1/16 < z.re
    linarith [show 19/4 ≤ b from le_max_left _ _]
  refine continue_on (connected_region _) hm (ExteriorRaw.meromorphic hr κ).meromorphicOn hin ?_
    (by change 4-1/16 < (4:ℂ).re;norm_num)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with u hu
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (show max (19/4) (ExteriorCircle.threshold κ+1) < u.re from hu)
  exact (agreement hr ha).2.symm.trans (ExteriorRaw.agreement hr hb).2

theorem residues (hr : 0 < R) :
    HasResidue (ExteriorRaw.raw R κ) (19/4) A ∧ A ≠ 0 ∧
    HasResidue (ExteriorRaw.raw R κ) 4 L ∧ L ≠ 0 := by
  have h₁ := ExteriorSeparate.interval hr (ExteriorSeparate.dominant radial)
  rw [show EdgeFactors.root .radial κ = 19/4 by norm_num [EdgeFactors.root,Cone.w₃,κ]] at h₁
  have ha : AnalyticAt ℂ (fun z => A/(z-19/4)) 4 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have hb : HasResidue (fun z => L/(z-4)) 4 L := by
    refine ⟨fun _ => L,analyticAt_const,rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (show z ≠ (4:ℂ) from hz))).symm
  have hc := (error hr).analytic (show (4:ℂ) ∈ region (4-1/16) from by
    change 4-1/16 < (4:ℂ).re;norm_num)
  have h : HasResidue (H R) 4 L := by
    simpa only [H,zero_add,add_zero] using ((zero_residue ha).add hb).add (zero_residue hc)
  exact ⟨h₁,actual.1,Connection.congr_residue h (germ hr),nonzero⟩

end Cue.ExteriorMerged
