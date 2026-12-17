import Cue.AbsoluteGrowth

/-! # Two coalescing branches of the exterior moment

A meromorphic coefficient with a simple pole is replaced by its
holomorphic product with the parameter difference. Differentiation
at the center then recovers the logarithmic term and its finite part. -/
noncomputable section
namespace Cue.AbsoluteCoalesce
open Complex Filter Set Metric AbsoluteDecay AbsoluteEdges EdgeFactors CompleteAbsolute
open AbsoluteJensen Endpoint
open scoped Topology

def mode (f : Face) (p : ℂ) (u : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  W (root f z-p) x * u z

variable {c p d a b : ℂ} {u v : ℂ → ℂ} {f g : Face}

theorem mode_analytic (f : Face) (p : ℂ) (h : AnalyticAt ℂ u c) (x : ℝ) :
    AnalyticAt ℂ (mode f p u x) c :=
  ((((diff_root f).analyticAt c).sub analyticAt_const).mul analyticAt_const).cexp.mul h

theorem mode_deriv (h : AnalyticAt ℂ u c) (hp : root f c = p)
    (ha : HasDerivAt (root f) a c) (x : ℝ) :
    HasDerivAt (mode f p u x) (a*x*u c + deriv u c) c := by
  have hd := (((ha.sub_const p).mul_const (x:ℂ)).cexp).mul h.differentiableAt.hasDerivAt
  simpa only [mode,W,hp,sub_self,zero_mul,exp_zero,one_mul] using hd

theorem circle {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 c, P z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ sphere c r, P z := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
  intro z hz
  exact he ((mem_sphere.mp hz).trans_lt hr)

theorem mode_growth (f : Face) (p : ℂ) (h : AnalyticAt ℂ u c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Growth (sphere c r) (mode f p u) := by
  filter_upwards [circle h.eventually_analyticAt] with r hr
  have hc : ContinuousOn u (sphere c r) :=
    fun z hz => (hr z hz).continuousAt.continuousWithinAt
  exact AbsoluteGrowth.prod
    (AbsoluteGrowth.wave (isCompact_sphere c r)
      ((diff_root f).continuous.sub continuous_const).continuousOn)
    (AbsoluteGrowth.fixed (isCompact_sphere c r) hc)

theorem moment_growth (h : -5 < c.re ∧ c.re < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Growth (sphere c r) M := by
  have hv : ∀ᶠ z in 𝓝 c, -5 < z.re ∧ z.re < 0 :=
    continuous_re.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  exact (circle hv).mono fun _ hr => AbsoluteGrowth.moment hr

theorem specified {U V : ℂ → ℂ} (hc : -5 < c.re ∧ c.re < 0)
    (hu : AnalyticAt ℂ U c) (hv : AnalyticAt ℂ V c) (h₁ : U c = -d) (h₂ : V c = d)
    (eu : ∀ᶠ z in 𝓝[≠] c, U z = (z-c) * exterior f z)
    (ev : ∀ᶠ z in 𝓝[≠] c, V z = (z-c) * exterior g z)
    (hp : root f c = p) (hq : root g c = p)
    (ha : HasDerivAt (root f) a c) (hb : HasDerivAt (root g) b c) (he : b-a = 1)
    (hs : ∀ᶠ z in 𝓝[≠] c, Small (fun x => W (-p) x * M x z -
      (branch f p z x + branch g p z x))) :
    ∀ᶠ x in atTop,
      ‖W (-p) x * M x c - (d*x + (deriv U c + deriv V c))‖ ≤ Real.exp (-x/8) := by
  let G (x : ℝ) (z : ℂ) := mode f p U x z + mode g p V x z
  let F (x : ℝ) (z : ℂ) := W (-p) x * M x z
  have h0 (x : ℝ) : G x c = 0 := by simp [G,mode,hp,hq,h₁,h₂,w_zero]
  have hA : ∀ᶠ z in 𝓝 c, ∀ x, AnalyticAt ℂ (G x) z := by
    filter_upwards [hu.eventually_analyticAt,hv.eventually_analyticAt] with z h i
    exact fun x => (mode_analytic f p h x).add (mode_analytic g p i x)
  have hF : ∀ᶠ x in atTop, Differentiable ℂ (F x) :=
    AbsoluteGrowth.holomorphic.mono fun x hx => hx.const_mul _
  have hB : ∀ᶠ r in 𝓝[>] (0:ℝ), Growth (sphere c r) F ∧ Growth (sphere c r) G := by
    filter_upwards [moment_growth hc,mode_growth f p hu,mode_growth g p hv] with r hm hU hV
    exact ⟨AbsoluteGrowth.prod
      (AbsoluteGrowth.wave (a := fun _ => -p) (isCompact_sphere _ _) continuousOn_const) hm,
      AbsoluteGrowth.add hU hV⟩
  have hH : ∀ᶠ z in 𝓝[≠] c, Small (fun x => F x z - G x z/(z-c)) := by
    filter_upwards [eu,ev,hs,self_mem_nhdsWithin] with z huv hvv hx hz
    apply hx.congr
    filter_upwards with x
    simp only [branch,F,G,mode,huv,hvv]
    have hn := sub_ne_zero.mpr (show z ≠ c from hz)
    field_simp
  filter_upwards [AbsoluteGrowth.divided h0 hA hF hB hH] with x hx
  have hD : deriv (G x) c = d*x + (deriv U c + deriv V c) := by
    change deriv (mode f p U x + mode g p V x) c = _
    rw [((mode_deriv hu hp ha x).add (mode_deriv hv hq hb x)).deriv,h₁,h₂]
    linear_combination (d*x)*he
  rwa [hD] at hx

theorem combined (hc : -5 < c.re ∧ c.re < 0)
    (hf : HasResidue (exterior f) c (-d)) (hg : HasResidue (exterior g) c d)
    (hp : root f c = p) (hq : root g c = p)
    (ha : HasDerivAt (root f) a c) (hb : HasDerivAt (root g) b c) (he : b-a = 1)
    (hs : ∀ᶠ z in 𝓝[≠] c, Small (fun x => W (-p) x * M x z -
      (branch f p z x + branch g p z x))) :
    ∃ L : ℂ, ∀ᶠ x in atTop,
      ‖W (-p) x * M x c - (d*x + L)‖ ≤ Real.exp (-x/8) := by
  obtain ⟨U,hu,h₁,eu⟩ := hf
  obtain ⟨V,hv,h₂,ev⟩ := hg
  exact ⟨_,specified hc hu hv h₁ h₂ eu ev hp hq ha hb he hs⟩

theorem difference (u : ℝ) (hc : -5 < c.re ∧ c.re < 0)
    (hf : HasResidue (exterior f) c d)
    (hp : root f c = 0) (ha : HasDerivAt (root f) a c)
    (hs : ∀ᶠ z in 𝓝[≠] c, Small (fun x => (M (x+u) z - M x z) -
      (branch f 0 z (x+u) - branch f 0 z x))) :
    ∀ᶠ x in atTop, ‖(M (x+u) c - M x c) - a*d*u‖ ≤ Real.exp (-x/8) := by
  obtain ⟨U,hu,h₁,eu⟩ := hf
  let G (x : ℝ) := mode f 0 U (x+u) - mode f 0 U x
  let F (x : ℝ) := M (x+u) - M x
  have h0 (x : ℝ) : G x c = 0 := by simp [G,mode,hp,w_zero]
  have hA : ∀ᶠ z in 𝓝 c, ∀ x, AnalyticAt ℂ (G x) z := by
    filter_upwards [hu.eventually_analyticAt] with z h
    exact fun x => (mode_analytic f 0 h _).sub (mode_analytic f 0 h x)
  have hF : ∀ᶠ x in atTop, Differentiable ℂ (F x) := by
    have h := AbsoluteGrowth.holomorphic
    filter_upwards [h,(tendsto_atTop_add_const_right atTop u tendsto_id).eventually h]
      with x hx ht
    exact ht.sub hx
  have hB : ∀ᶠ r in 𝓝[>] (0:ℝ), Growth (sphere c r) F ∧ Growth (sphere c r) G := by
    filter_upwards [moment_growth hc,mode_growth f 0 hu] with r hm hU
    exact ⟨AbsoluteGrowth.sub (AbsoluteGrowth.shift hm u) hm,
      AbsoluteGrowth.sub (AbsoluteGrowth.shift hU u) hU⟩
  have hH : ∀ᶠ z in 𝓝[≠] c, Small (fun x => F x z - G x z/(z-c)) := by
    filter_upwards [eu,hs,self_mem_nhdsWithin] with z huv hx hz
    apply hx.congr
    filter_upwards with x
    simp only [branch,F,G,mode,Pi.sub_apply,huv]
    have hn := sub_ne_zero.mpr (show z ≠ c from hz)
    field_simp
  filter_upwards [AbsoluteGrowth.divided h0 hA hF hB hH] with x hx
  have hD : deriv (G x) c = a*d*u := by
    change deriv (mode f 0 U (x+u) - mode f 0 U x) c = _
    rw [((mode_deriv hu hp ha (x+u)).sub (mode_deriv hu hp ha x)).deriv,h₁,ofReal_add]
    ring
  rwa [hD] at hx

end Cue.AbsoluteCoalesce
