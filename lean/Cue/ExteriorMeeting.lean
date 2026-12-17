import Cue.ExteriorPoles
import Cue.AbsoluteFinite

/-! # The remaining coincidence of two nonconstant exponents

At k = -13/4 the fourth and second branches both have exponent 4,
below the radial exponent 19/4. Both coefficients are regular.
The leading scalar of the original shift vanishes at this k. -/
noncomputable section
namespace Cue.ExteriorMeeting
open Complex Filter Set EdgeFactors AbsoluteForm AbsoluteSpecial AbsoluteGamma
open AbsoluteDecay AbsoluteCoalesce AbsoluteJensen
open scoped Real Topology

def κ : ℂ := -13/4
def A := B .radial κ
def L := B .triple κ + B .pair κ

theorem radial : κ ∈ AbsoluteLeading.domain .radial := by
  norm_num [κ,AbsoluteLeading.domain,AbsoluteDominant.region]

theorem g34 : g (-3/4) ≠ 0 := by
  rw [AbsoluteForm.next (-3/4)]
  exact mul_ne_zero (by norm_num) (g_pos (by norm_num))

theorem g14 : g (-1/4) ≠ 0 := by
  rw [AbsoluteForm.next (-1/4)]
  exact mul_ne_zero (by norm_num) (g_pos (by norm_num))

theorem regular (f : Face) : Q f κ ≠ 0 := by
  cases f with
  | triple =>
    rw [Q]
    exact mul_ne_zero (g_pos (by norm_num [κ])) (by norm_num [κ];simpa only [neg_div] using g34)
  | radial => exact ExteriorSeparate.denominator (ExteriorSeparate.dominant radial)
  | pair =>
    rw [Q]
    exact mul_ne_zero (by norm_num [κ];simpa only [neg_div] using g34) (g_pos (by norm_num [κ]))

theorem analytic (f : Face) : AnalyticAt ℂ (B f) κ :=
  ((analyticP f).analyticAt κ).div ((analyticQ f).analyticAt κ) (regular f)

theorem scalars : c₄ * (9/4:ℂ)^κ + 6*c₂ * (16:ℂ)^κ ≠ 0 := by
  let a := 81*Real.sqrt 3/(512*π) * (9/4:ℝ)^(-13/4:ℝ) +
    6*(32*Real.sqrt 3*Real.sqrt 2/(9*π)) * (16:ℝ)^(-13/4:ℝ)
  have hp : 0 < a := by unfold a;positivity
  have he := ofReal_ne_zero.mpr hp.ne'
  unfold a at he
  rw [ofReal_add,ofReal_mul,ofReal_mul,ofReal_cpow (by norm_num),
    ofReal_cpow (by norm_num)] at he
  rw [c₂_eq]
  simpa only [κ,c₄,U,V,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_neg] using he

theorem nonzero : L ≠ 0 := by
  have he : L = (c₄ * (9/4:ℂ)^κ + 6*c₂ * (16:ℂ)^κ) *
      (g (13/4)^2 * g (-1/4) / g (-3/4)) := by
    norm_num [L,B,P,Q,κ,g2,g4]
    ring
  rw [he]
  exact mul_ne_zero scalars (div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (g_pos (by norm_num))) g14) g34)

def p : ℂ := 65/16
def term (f : Face) := mode f p (B f)
def sum (x : ℝ) (z : ℂ) := term .triple x z + term .radial x z + term .pair x z

theorem small : ∀ᶠ z in 𝓝[≠] κ, Small (fun x => W (-p) x * M x z - sum x z) := by
  filter_upwards [AbsoluteTransitions.around
    (show -209/64 < κ.re ∧ κ.re < -207/64 by norm_num [κ])] with k hk
  obtain ⟨_,_,_,_,he⟩ := ExteriorGerm.realize hk.1
  have aux {e : Frobenius.Expansion} (h : ExteriorGerm.Matches k e) :
      Small (fun x => W (-p) x * M x k - sum x k) := by
    obtain ⟨h₄,h₃,h₂⟩ := ExteriorFinal.unique hk.1 h
    have h' := (((slow (a := -p) (by norm_num [p]) e.h₀).add
      (correction (a := Cone.w₄ k-p) (by norm_num [Cone.w₄,p];linarith [hk.2.1]) e.h₄)).add
      (correction (a := Cone.w₃ k-p) (by norm_num [Cone.w₃,p];linarith [hk.2.1]) e.h₃)).add
      (correction (a := Cone.w₂ k-p) (by norm_num [Cone.w₂,p];linarith [hk.2.1]) e.h₂)
    apply h'.congr
    filter_upwards [AbsoluteEdges.modes h p] with x hx
    simp only [sum,term,mode,root,CompleteAbsolute.convert_formula hk.1,
      CompleteAbsolute.exterior,hx,h₄,h₃,h₂]
    ring
  exact aux he

theorem centered : ∀ᶠ x in atTop, ‖W (-p) x * M x κ - sum x κ‖ ≤ Real.exp (-x/8) := by
  let D (x : ℝ) (z : ℂ) := W (-p) x * M x z - sum x z
  have h : ∀ᶠ z in 𝓝 κ, ∀ x, AnalyticAt ℂ (sum x) z := by
    filter_upwards [(analytic .triple).eventually_analyticAt,(analytic .radial).eventually_analyticAt,
      (analytic .pair).eventually_analyticAt] with z ha hb hc x
    exact ((mode_analytic .triple p ha x).add (mode_analytic .radial p hb x)).add
      (mode_analytic .pair p hc x)
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp (h.and (eventually_nhdsWithin_iff.mp small))
  obtain ⟨r,⟨hr,hr'⟩,hm,ha,hb,hc⟩ :=
    (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < d from
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)))
      ((moment_growth (c := κ) (by norm_num [κ])).and
        ((mode_growth .triple p (analytic .triple)).and
          ((mode_growth .radial p (analytic .radial)).and (mode_growth .pair p (analytic .pair)))))).exists
  have hg : Growth (Metric.sphere κ r) D :=
    AbsoluteGrowth.sub (AbsoluteGrowth.prod
      (AbsoluteGrowth.wave (a := fun _ => -p) (isCompact_sphere _ _) continuousOn_const) hm)
      (AbsoluteGrowth.add (AbsoluteGrowth.add ha hb) hc)
  refine transfer hr hg ?_ ?_
  · filter_upwards [AbsoluteGrowth.holomorphic] with x hx z hz
    exact ((analyticAt_const.mul (hx.analyticAt z))).sub
      ((he (Metric.closedBall_subset_ball hr' hz)).1 x)
  intro z hz
  exact (he ((Metric.mem_sphere.mp hz).trans_lt hr')).2 (Metric.ne_of_mem_sphere hz hr.ne')

theorem estimate : ∀ᶠ x in atTop,
    ‖W (-4) x * M x κ - (W (3/4) x * A + L)‖ ≤ Real.exp (-x/16) := by
  filter_upwards [centered] with x hx
  have he : W (-4) x * M x κ - (W (3/4) x * A + L) =
      W (1/16) x * (W (-p) x * M x κ - sum x κ) := by
    simp only [sum,term,mode,A,L,mul_sub,mul_add,← mul_assoc,w_mul]
    norm_num [root,Cone.w₄,Cone.w₃,Cone.w₂,κ,p,w_zero]
    ring
  rw [he,norm_mul,w_norm]
  apply (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  norm_num
  exact le_of_eq (by ring)

theorem actual :
    A ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(t:ℂ)^((4:ℕ)) * Physical.original κ (1+t) -
        ((t:ℂ)^(-3/4:ℂ) * A + L)‖ ≤ t^(1/16:ℝ) := by
  refine ⟨AbsoluteLeading.nonzero radial,nonzero,?_⟩
  filter_upwards [self_mem_nhdsWithin,AbsoluteLog.log_limit.eventually estimate] with u hu hx
  have hp : 0 < u := hu
  have he : t (-Real.log u) = u := by rw [t,neg_neg,Real.exp_log hp]
  have hr : Real.exp (- -Real.log u / 16) = u^(1/16:ℝ) := by
    rw [neg_neg,Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [← w_power,← w_power,M,he,neg_neg,cpow_ofNat,hr] at hx
  simpa only [neg_div] using hx

end Cue.ExteriorMeeting
