import Cue.AbsoluteNormal

/-! # The three dominance limits without any arithmetic exclusion

The scaled moments converge locally uniformly on their open strips.
This includes real parameters at which other Frobenius modes resonate.
It also gives convergence after any number of parameter derivatives. -/
noncomputable section
namespace Cue.AbsoluteLeading
open Complex Filter Set EdgeFactors AbsoluteForm AbsoluteDominant AbsoluteBounds AbsoluteNormal Metric
open scoped Topology

def domain (f : Face) := {z : ℂ | z.re ∈ region f}

theorem isOpen_domain (f : Face) : IsOpen (domain f) :=
  (isOpen_region f).preimage continuous_re

variable {f : Face} {k : ℂ}

theorem nonzero (hr : k ∈ domain f) : B f k ≠ 0 := by
  apply div_ne_zero _ (regular (show k.re ∈ region f from hr))
  have h {z : ℂ} (hz : 0 < z.re) : g z ≠ 0 :=
    inv_ne_zero (Gamma_ne_zero_of_re_pos hz)
  have hk : k.re < 0 := by
    cases f <;> simp only [domain,region,mem_setOf_eq,mem_Iio,mem_Ioo] at hr <;> linarith
  have hx := pow_ne_zero 2 (h (z := -k) (by simpa using hk))
  have hc := ExteriorOrders.prefactor_ne f
  cases f with
  | triple =>
    change k.re < -4 at hr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc
      (cpow_ne_zero_iff.mpr (.inl (by norm_num : (9/4:ℂ) ≠ 0)))) hx)
      (h (z := -k-7/2) (by norm_num;linarith))
  | radial =>
    change -4 < k.re ∧ k.re < -5/2 at hr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc
      (cpow_ne_zero_iff.mpr (.inl (by norm_num : (18:ℂ) ≠ 0)))) hx)
      (h (z := -k-1) (by norm_num;linarith))
  | pair =>
    change -5/2 < k.re ∧ k.re < -5/4 at hr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc
      (cpow_ne_zero_iff.mpr (.inl (by norm_num : (16:ℂ) ≠ 0)))) hx)
      (h (z := k+3) (by norm_num;linarith))

theorem uniform (f : Face) : TendstoLocallyUniformlyOn
    (fun t z => scaled f z t) (B f) (𝓝[>] 0) (domain f) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε k hk
  have hr : k.re ∈ region f := hk
  obtain ⟨r,D,hp,he⟩ := equicontinuity hr
  have h : 0 < ε/5 := by positivity
  let U := {z : ℂ | z ∈ ball k r ∧ z ∈ domain f ∧
    D*dist z k < ε/5 ∧ dist (B f z) (B f k) < ε/5}
  have hu : U ∈ 𝓝 k := by
    have hd : ContinuousAt (fun z => D*dist z k) k := by fun_prop
    exact inter_mem (ball_mem_nhds k hp) (inter_mem ((isOpen_domain f).mem_nhds hk)
      (inter_mem (hd.eventually (gt_mem_nhds (by simpa using h)))
        (Metric.tendsto_nhds.mp (analytic hr).continuousAt.tendsto _ h)))
  obtain ⟨z,hz,hn⟩ := (Eventually.and
    (show ∀ᶠ z in 𝓝[≠] k, z ∈ U from mem_nhdsWithin_of_mem_nhds hu)
    (ExteriorContinuation.nearby k)).exists
  have hc := Metric.tendsto_nhds.mp (generic f hn hz.2.1) _ h
  refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,?_⟩
  filter_upwards [he,hc] with t ht hv
  intro u hu'
  have h₁ := (ht z hz.1).trans_lt hz.2.2.1
  have h₂ := (ht u hu'.1).trans_lt hu'.2.2.1
  have h₃ := hz.2.2.2
  have h₄ := hu'.2.2.2
  rw [dist_comm (B f z)] at h₃
  rw [dist_comm (scaled f u t)] at h₂
  rw [dist_comm (scaled f z t)] at hv
  have ha := dist_triangle (B f u) (B f k) (B f z)
  have hb := dist_triangle (B f u) (B f z) (scaled f z t)
  have hc' := dist_triangle (B f u) (scaled f z t) (scaled f k t)
  have hd := dist_triangle (B f u) (scaled f k t) (scaled f u t)
  linarith

theorem limit (hr : k ∈ domain f) :
    B f k ≠ 0 ∧ Tendsto (scaled f k) (𝓝[>] 0) (𝓝 (B f k)) ∧
      Tendsto (CompleteAbsolute.exterior f) (𝓝[≠] k) (𝓝 (B f k)) := by
  refine ⟨nonzero hr,(uniform f).tendsto_at hr,?_⟩
  exact ((analytic (show k.re ∈ region f from hr)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' (ExteriorContinuation.germs f k)

theorem derivatives (f : Face) (n : ℕ) : TendstoLocallyUniformlyOn
    (fun t => iteratedDeriv n (fun z => scaled f z t)) (iteratedDeriv n (B f))
    (𝓝[>] 0) (domain f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using uniform f
  | succ n ih =>
    have hd : ∀ᶠ t : ℝ in 𝓝[>] 0,
        DifferentiableOn ℂ (iteratedDeriv n (fun z => scaled f z t)) (domain f) := by
      filter_upwards [near] with t ht
      have ha (j : ℕ) (z : ℂ) : AnalyticAt ℂ
          (iteratedDeriv j (fun a => scaled f a t)) z := by
        induction j with
        | zero =>
          rw [iteratedDeriv_zero]
          exact (holomorphic f ht.1 ht.2).analyticAt _
        | succ j hj =>
          rw [iteratedDeriv_succ]
          exact hj.deriv
      exact fun z _ => (ha n z).differentiableAt.differentiableWithinAt
    simpa only [iteratedDeriv_succ,Function.comp_def] using
      ih.deriv hd (isOpen_domain f)

end Cue.AbsoluteLeading
