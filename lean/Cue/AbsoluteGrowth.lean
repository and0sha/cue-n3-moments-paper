import Cue.AbsoluteJensen
import Cue.AbsoluteEdges

/-! # A uniform, coarse exponential bound on the parameter circle -/
noncomputable section
namespace Cue.AbsoluteGrowth
open Complex Filter Set Metric AbsoluteDecay AbsoluteJensen
open scoped Topology

variable {s : Set ℂ} {F G : ℝ → ℂ → ℂ} {a : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem fixed (hs : IsCompact s) (ha : ContinuousOn a s) :
    Growth s (fun _ => a) := by
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn ha
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop D] with x hx
  intro z hz
  rw [one_mul]
  exact (hD z hz).trans ((hx.trans (le_add_of_nonneg_right zero_le_one)).trans
    (Real.add_one_le_exp _))

theorem prod (hf : Growth s F) (hg : Growth s G) :
    Growth s (fun x z => F x z * G x z) := by
  obtain ⟨A,ha⟩ := hf
  obtain ⟨B,hb⟩ := hg
  refine ⟨A+B,?_⟩
  filter_upwards [ha,hb] with x h₁ h₂
  intro z hz
  rw [norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h₁ z hz) (h₂ z hz) (norm_nonneg _) (Real.exp_pos _).le

theorem sub (hf : Growth s F) (hg : Growth s G) :
    Growth s (fun x z => F x z - G x z) := by
  obtain ⟨A,ha⟩ := hf
  obtain ⟨B,hb⟩ := hg
  refine ⟨max A B+1,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with x h₁ h₂ hx
  intro z hz
  have hp : 0 ≤ x := by linarith
  have hm : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [add_mul,one_mul,Real.exp_add]
  apply (norm_sub_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
  rw [mul_two]
  exact add_le_add ((h₁ z hz).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)))
    ((h₂ z hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)))

theorem add (hf : Growth s F) (hg : Growth s G) :
    Growth s (fun x z => F x z + G x z) := by
  have hn : Growth s (fun x z => -G x z) := by simpa only [Growth,norm_neg] using hg
  simpa only [sub_neg_eq_add] using sub hf hn

theorem shift (hf : Growth s F) (u : ℝ) : Growth s (fun x z => F (x+u) z) := by
  obtain ⟨A,ha⟩ := hf
  refine ⟨A+1,?_⟩
  filter_upwards [eventually_ge_atTop (A*u),
    (tendsto_atTop_add_const_right atTop u tendsto_id).eventually ha] with x hx h
  intro z hz
  exact (h z hz).trans (Real.exp_le_exp.mpr (by simp only [id_eq];linarith))

theorem wave (hs : IsCompact s) (ha : ContinuousOn a s) :
    Growth s (fun x z => W (a z) x) := by
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn ha
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  intro z hz
  rw [w_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((re_le_norm _).trans (hD z hz)) hx)

theorem near : ∀ᶠ x in atTop, 1+t x ∈ EdgeWeak.I false :=
  (small_t.eventually AbsoluteBounds.near).mono fun _ ht => ht.2

theorem holomorphic : ∀ᶠ x in atTop, Differentiable ℂ (M x) :=
  near.mono fun _ ht z => (FirstMoment.analytic ht z).differentiableAt

theorem moment (hs : ∀ z ∈ s, -5 < z.re ∧ z.re < 0) : Growth s M := by
  let L := FirstAsymptotic.amplitude (-5)
  have hl := (FirstAsymptotic.limit (k := -5) (by norm_num)).comp small_t
  have hb : ∀ᶠ x in atTop, ‖M x (-5)‖ ≤ Real.exp (11*x) * (‖L‖+1) := by
    filter_upwards [hl.norm.eventually_lt_const (lt_add_one _)] with x hx
    change ‖(t x:ℂ)^(-(4*(-5:ℂ)+9)) * M x (-5)‖ < ‖L‖+1 at hx
    rw [w_power,norm_mul,w_norm,show (4*(-5:ℂ)+9).re*x = -(11*x) by norm_num,
      Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)] at hx
    exact hx.le
  let C := ‖Physical.original 0 1‖
  have hm (x : ℝ) : ‖M x (0:ℝ)‖ = C := by simp [C,M,Physical.original]
  refine ⟨12,?_⟩
  filter_upwards [near,hb,eventually_ge_atTop (‖L‖+2*C+1)] with x ht hx hp
  intro z hz
  have h := FirstMoment.moment_bound (hs z hz).1 (hs z hz).2 ht
  change ‖M x z‖ ≤ ‖M x ((-5:ℝ):ℂ)‖ + ‖M x (0:ℝ)‖ + ‖M x (0:ℝ)‖ at h
  rw [hm,ofReal_neg,ofReal_ofNat] at h
  have hc : 0 ≤ C := norm_nonneg _
  have he : 1 ≤ Real.exp (11*x) := Real.one_le_exp (by linarith [norm_nonneg L])
  rw [show 12*x = 11*x+x by ring,Real.exp_add]
  have ht' := mul_le_mul_of_nonneg_left
    (show ‖L‖+1+2*C ≤ Real.exp x by linarith [Real.add_one_le_exp x])
    (Real.exp_pos (11*x)).le
  nlinarith

theorem mono {s' : Set ℂ} (h : Growth s F) (hs : s' ⊆ s) : Growth s' F := by
  obtain ⟨A,ha⟩ := h
  exact ⟨A,ha.mono fun _ hx z hz => hx z (hs hz)⟩

theorem div_center (hR : 0 < R) (h : Growth (sphere c R) F) (h₀ : ∀ x, F x c = 0) :
    Growth (sphere c R) (fun x => dslope (F x) c) := by
  have hn (z : ℂ) (hz : z ∈ sphere c R) : z-c ≠ 0 := sub_ne_zero.mpr
    (by intro he;rw [mem_sphere,he,dist_self] at hz;exact hR.ne hz)
  have hi : ContinuousOn (fun z => (z-c)⁻¹) (sphere c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hn
  obtain ⟨A,ha⟩ := prod h (fixed (isCompact_sphere _ _) hi)
  refine ⟨A,ha.mono fun x hx z hz => ?_⟩
  have he := sub_smul_dslope (F x) c z
  rw [smul_eq_mul,h₀ x,sub_zero] at he
  have ht : ‖F x z * (z-c)⁻¹‖ ≤ Real.exp (A*x) := hx z hz
  rwa [← he,mul_comm (z-c),mul_assoc,mul_inv_cancel₀ (hn z hz),mul_one] at ht

theorem divided (h₀ : ∀ x, G x c = 0)
    (hg : ∀ᶠ z in 𝓝 c, ∀ x, AnalyticAt ℂ (G x) z)
    (hf : ∀ᶠ x in atTop, Differentiable ℂ (F x))
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), Growth (sphere c r) F ∧ Growth (sphere c r) G)
    (hp : ∀ᶠ z in 𝓝[≠] c, Small (fun x => F x z - G x z/(z-c))) :
    ∀ᶠ x in atTop, ‖F x c - deriv (G x) c‖ ≤ Real.exp (-x/8) := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp
    (hg.and (eventually_nhdsWithin_iff.mp hp))
  obtain ⟨r,⟨hr,hr'⟩,hb',hg'⟩ :=
    (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < d from
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd))) hb).exists
  let H (x : ℝ) (z : ℂ) := F x z - dslope (G x) c z
  have ha : ∀ᶠ x in atTop, AnalyticOnNhd ℂ (H x) (closedBall c r) := by
    filter_upwards [hf] with x hx
    have hD : DifferentiableOn ℂ (G x) (ball c d) :=
      fun z hz => ((he (mem_ball.mp hz)).1 x).differentiableAt.differentiableWithinAt
    have hs := (Complex.differentiableOn_dslope (ball_mem_nhds c hd)).mpr hD
    exact fun z hz => (hx.analyticAt z).sub
      (hs.analyticOnNhd isOpen_ball z (closedBall_subset_ball hr' hz))
  have hs (z : ℂ) (hz : z ∈ sphere c r) : Small (fun x => H x z) := by
    have hn : z ≠ c := by intro h;rw [mem_sphere,h,dist_self] at hz;exact hr.ne hz
    apply ((he ((mem_sphere.mp hz).trans_lt hr')).2 hn).congr
    filter_upwards with x
    have e := sub_smul_dslope (G x) c z
    rw [smul_eq_mul,h₀ x,sub_zero] at e
    unfold H
    rw [← e,mul_comm (z-c),mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn)]
  have ht := transfer hr (sub hb' (div_center hr hg' h₀)) ha hs
  simpa only [H,dslope_same] using ht

end Cue.AbsoluteGrowth
