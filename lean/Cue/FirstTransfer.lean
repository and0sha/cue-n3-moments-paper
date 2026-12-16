import Cue.FirstJoint
import Cue.FirstWeight
import Cue.EdgeResidue

/-! # Moving the first exterior residue to a nonzero leading term

At k = −5 the rightmost exponent is 11. Clearing the indicial factors
before continuing in k avoids dividing by them at resonances. -/
noncomputable section
namespace Cue.FirstTransfer
open EdgeFactors EdgeResidue EdgeMellin EdgeRec Cone EdgeData
open ResiduePhysical WeylCutoff Filter Set MeasureTheory Asymptotics
open scoped Topology

theorem tail : ResidueWindow.Tail 11 (physical false χ (-5)) := by
  constructor
  · have hc : ContinuousOn (fun t : ℝ => Physical.original (-5) (1+sign false*t)) (Ioi 0) := by
      intro t ht
      have h : 1 < 1+sign false*t := by simpa [sign] using (show 0 < t from ht)
      exact ((FirstWeight.continuous h (-5)).comp
        (f := fun t => 1+sign false*t) (by fun_prop)).continuousWithinAt
    exact (smooth.continuous.continuousOn.mul hc).locallyIntegrableOn measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop ((1:ℝ)/2)] with t ht
    simp [physical,Strip.physical,away ht]
  · have h := FirstAsymptotic.limit (k := -5) (by norm_num)
    let C := ‖FirstAsymptotic.amplitude (-5)‖ + 1
    refine IsBigO.of_bound C ?_
    filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one _)),
      self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t ht ht' hχ
    have hp : 0 < t := ht'
    have ha : ‖(t:ℂ)^(-(4*(-5:ℂ)+9)) * Physical.original (-5) (1+t)‖ < C := ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      show (-(4*(-5:ℂ)+9)).re = 11 by norm_num] at ha
    simp only [physical,Strip.physical,sign,Bool.false_eq_true,if_false,hχ,one_mul]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),Real.rpow_neg hp.le,← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm]
    exact ha.le

theorem finite {k w : ℂ} (hk : -1 < k.re) (hw : 4 < w.re) (n : ℕ) :
    CommonDen.denom (ind k) (n+1) (w-1) * mellin (physical false χ k) w =
      numerator false n k w := by
  rw [← initial_eq]
  suffices ∀ (m : ℕ) (z : ℂ) (f : Space false), 3 < z.re →
      CommonDen.denom (ind k) m z * initial k f z =
        initial k ((EdgeRec.next k)^[m] f) (z+m) from
    this (n+1) (w-1) (profile false) (by simp; linarith)
  intro m
  induction m with
  | zero => intros; simp [CommonDen.denom]
  | succ m ih =>
    intro z f hz
    rw [CommonDen.succ,mul_assoc,recurrence hk f z hz,ih (z+1) _
      (by rw [Complex.add_re,Complex.one_re];linarith),Function.iterate_succ_apply,
      Nat.cast_succ,show z + ((m:ℂ)+1) = z+1+m by ring]

theorem denom_k (n : ℕ) (w : ℂ) :
    Differentiable ℂ (fun k => CommonDen.denom (ind k) n w) := by
  induction n generalizing w with
  | zero => simp [CommonDen.denom,differentiable_const]
  | succ n ih =>
    simp_rw [CommonDen.succ]
    exact (ih _).mul (by unfold ind c;fun_prop)

theorem nonzero (n : ℕ) : tailProd .triple n (-5) 11 ≠ 0 := by
  rw [tailProd]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr ?_)
  · norm_num [rest,left,EdgeFactors.right,w₂,w₃,c]
  intro j _
  simp only [ind,c,ne_eq,mul_eq_zero]
  push Not
  repeat' constructor
  all_goals intro h; have h' := congrArg Complex.re h; norm_num at h' <;> linarith

def strip := {z : ℂ | -6 < z.re} ∩ {z : ℂ | z.re < 0}

theorem connected : IsPreconnected strip :=
  ((convex_halfSpace_gt Complex.reLm.isLinear (-6)).inter
    (convex_halfSpace_lt Complex.reLm.isLinear 0)).isPreconnected

theorem num_k {V : ℂ → ℂ} {k : ℂ} (hv : Differentiable ℂ V) (hk : k ∈ strip)
    (n : ℕ) (hz : 15 < (V k).re + n) :
    AnalyticAt ℂ (fun z => numerator false n z (V z)) k := by
  have h := hv.sub_const 1
  refine FirstJoint.joint (h.add_const ((n+1:ℕ):ℂ)) (EdgeParams.shifted false h (n+1)).1
    hk.1 hk.2 ?_
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast
  linarith

theorem original_k {k w : ℂ} (hk : k ∈ strip) (hw : 16 < w.re) :
    AnalyticAt ℂ (fun z => mellin (physical false χ z) w) k := by
  simp_rw [← initial_eq]
  refine FirstJoint.joint (V := fun _ => w-1) (H := fun _ => (profile false).val (w-1))
    (differentiable_const _) (profile false).property.1 hk.1 hk.2 ?_
  rw [Complex.sub_re,Complex.one_re]
  linarith

theorem at_five {w : ℂ} (hw : 16 < w.re) (n : ℕ) :
    CommonDen.denom (ind (-5)) (n+1) (w-1) * mellin (physical false χ (-5)) w =
      numerator false n (-5) w := by
  have ha : AnalyticOnNhd ℂ
      (fun k => CommonDen.denom (ind k) (n+1) (w-1) * mellin (physical false χ k) w) strip :=
    fun k hk => ((denom_k _ _).analyticAt k).mul (original_k hk hw)
  have hb : AnalyticOnNhd ℂ (fun k => numerator false n k w) strip :=
    fun k hk => num_k (V := fun _ => w) (differentiable_const _) hk n
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb connected
    (show (-1/2:ℂ) ∈ strip by norm_num [strip]) _ (show (-5:ℂ) ∈ strip by norm_num [strip])
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show -1 < (-1/2:ℂ).re by norm_num)] with k hk
  exact finite hk (by linarith) n

theorem at_pole {w : ℂ} (hw : 11 < w.re) (n : ℕ) (hn : 5 ≤ n) :
    (w-11)*tailProd .triple n (-5) w * mellin (physical false χ (-5)) w =
      numerator false n (-5) w := by
  have ha : AnalyticOnNhd ℂ
      (fun z => (z-11)*tailProd .triple n (-5) z * mellin (physical false χ (-5)) z)
      (ResidueWindow.region 11) :=
    fun z hz => ((analyticAt_id.sub analyticAt_const).mul
      ((diff_w _ _ _).analyticAt z)).mul (tail.analytic hz)
  have hb : AnalyticOnNhd ℂ (numerator false n (-5)) (ResidueWindow.region 11) := by
    intro z hz
    have h₁ : 11 < z.re := hz
    exact FirstJoint.numerator_w _ _ (by linarith [show (5:ℝ) ≤ n by exact_mod_cast hn])
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb (ResidueWindow.connected_region _)
    (show (20:ℂ) ∈ ResidueWindow.region 11 by norm_num [ResidueWindow.region]) _ hw
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 16 < (20:ℂ).re by norm_num)] with z hz
  have he := at_five hz n
  rw [product .triple,show root .triple (-5) = 11 by norm_num [root,w₄]] at he
  exact he

end Cue.FirstTransfer
