import Cue.LimitDouble
import Cue.LimitGrowth
import Cue.VerticalGamma

/-! # From a parameter recurrence to a holomorphic periodic discrepancy -/
noncomputable section
namespace Cue.LimitPeriodic
open Filter Set Complex EdgeFactors EdgeResidue ResidueParameter PrincipalRatios
open PrincipalPart LimitGrowth LimitFill LimitDouble StepRate
open scoped Topology Real

variable {k : ℂ} {f : Face}

def error (f : Face) (k : ℂ) := amplitude true f k - ratio f k * amplitude false f k

def Clears (f : Face) := ∀ k : ℂ, -1 < k.re → Regular k (error f)

theorem analytic_error (hk : k ∈ domain) (f : Face) : AnalyticAt ℂ (error f) k :=
  (varies true f k hk).sub ((regular f k hk).mul (varies false f k hk))

theorem sign_rule (k : ℂ) (f : Face) :
    ratio f (k-1) * num false f k = num true f k * ratio f k := by
  cases f
  · simp [ratio,num]
  · simp only [ratio,num,ResiduePhysical.sign,if_true,if_false,Bool.false_eq_true,
      Complex.ofReal_one,Complex.ofReal_neg,mul_sub,mul_one,cos_sub_pi]
    ring
  · simp only [ratio,num,mul_sub,mul_one,cot_eq_cos_div_sin,cos_sub_pi,sin_sub_pi,neg_div_neg_eq]
    ring

theorem step (h : ∀ i, Recurs i f) (hk : k ∈ domain) (hp : 0 < k.re) :
    den f k * error f (k-1) = num true f k * error f k := by
  rw [error,error,mul_sub,h true k hk hp,mul_left_comm _ (ratio _ _),h false k hk hp,
    ← mul_assoc,sign_rule,mul_assoc,mul_sub]

theorem nz (f : Face) (hk : 0 < k.re) : num true f k ≠ 0 := by
  cases f <;> simp [num,ResiduePhysical.sign]
  all_goals repeat' constructor
  all_goals intro h;have hx := congrArg re h;norm_num at hx; linarith

def pos := {z : ℂ | 0 < z.re}

theorem normalize (h : ∀ i, Recurs i f) (hr : Clears f) :
    ∃ G : ℂ → ℂ, (∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z ∧ G z ≠ 0) ∧
      PolyBound G ∧ ∀ z : ℂ, 0 < z.re →
        G (z+1) * fill (error f) (z+1) = G z * fill (error f) z := by
  obtain ⟨G,ha,hg,hm⟩ := VerticalGamma.normalizer f
  let F (z : ℂ) := G z * fill (error f) z
  have hx (z : ℂ) (hz : -1 < z.re) : AnalyticAt ℂ F z :=
    (ha _ hz).1.mul (analytic (hr _ hz))
  have hF : AnalyticOnNhd ℂ F pos :=
    fun z hz => hx z (lt_trans (by norm_num) hz)
  have hF' : AnalyticOnNhd ℂ (fun z => F (z+1)) pos := by
    intro z hz
    change 0 < z.re at hz
    exact (hx (z+1) (by simp;linarith)).comp (f := fun z => z+1) (analyticAt_id.add analyticAt_const)
  refine ⟨G,ha,hm,fun z hz => hF'.eqOn_of_preconnected_of_eventuallyEq hF
    (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
    (z₀ := 1+I) (by simp [pos]) ?_ hz⟩
  filter_upwards [continuous_im.continuousAt.eventually_ne (show (1+I).im ≠ 0 by simp),
    (isOpen_lt continuous_const continuous_re).mem_nhds (show 0 < (1+I).re by simp)]
    with w hi hw
  have hh : 0 < w.re := hw
  have hp : 0 < (w+1).re := by simp;linarith
  have hw' : w ∈ domain := ⟨by linarith,off_axis hi⟩
  have hu : w+1 ∈ domain := ⟨by linarith,off_axis (by simpa using hi)⟩
  have hs := step h hu hp
  have hg' := hg _ hp
  rw [add_sub_cancel_right] at hs hg'
  unfold F
  rw [equal (analytic_error hu _),equal (analytic_error hw' _)]
  apply mul_left_cancel₀ (nz f hp)
  rw [mul_left_comm,← hs,← mul_assoc,hg',mul_left_comm,mul_assoc]

theorem vanish (hr : Clears f) (h₀ : fill (error f) 0 = 0)
    {G : ℂ → ℂ} (ha : ∀ z : ℂ, -1 < z.re → AnalyticAt ℂ G z ∧ G z ≠ 0)
    (hc : ∀ z : ℂ, 0 < z.re → G z * fill (error f) z = G 1 * fill (error f) 1)
    (hk : k ∈ domain) :
    amplitude true f k = ratio f k * amplitude false f k := by
  let F (z : ℂ) := G z * fill (error f) z
  have hF : AnalyticOnNhd ℂ F {z : ℂ | -1 < z.re} :=
    fun z hz => (ha z hz).1.mul (analytic (hr _ hz))
  have he : F =ᶠ[𝓝 1] fun _ => F 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by simp)] with z hz using hc z hz
  have hh := hF.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => F 1)
    (fun _ _ => analyticAt_const) (convex_halfSpace_gt reLm.isLinear _).isPreconnected
    (by simp : (-1:ℝ) < (1:ℂ).re) he
  have hx := (hh (show k ∈ {z : ℂ | -1 < z.re} from hk.1)).trans
    (hh (show (0:ℂ) ∈ {z : ℂ | -1 < z.re} by simp)).symm
  unfold F at hx
  rw [h₀,mul_zero,equal (analytic_error hk _)] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (ha k hk.1).2)

end Cue.LimitPeriodic
