import Cue.ConeInner
import Cue.Transverse

/-!
# An integrable majorant for the actual scaled cone

Recenter the moving zero by y = u x. This is needed on the minus
side for negative Re k. On the plus side we take u = 1. All estimates
are uniform in (a,v) up to both faces and at their intersection.
-/
noncomputable section
namespace Cue.ConeMajorant

open Cue.ConeInner Cue.ConeBounds Cue.TripleCone Cue.Mellin
open Filter Real Set MeasureTheory
open scoped Topology ContDiff

variable {a v σ q x t y u : ℝ}

private theorem norm_lower (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hq : 0 < q) (hd : q ≤ 1/16) (hy : disk y t) :
    6 * |σ*adjust σ a v (q*y) + q| ≤ 2*q * ‖model σ a v q y t‖ := by
  have hb : |q*y| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hq.le hy.1)]
    exact (mul_le_mul hd (show y ≤ 4 by nlinarith [hy.2, sq_nonneg t])
      hy.1 (by norm_num)).trans (by norm_num)
  have hz : |q*t| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_mul hd (show |t| ≤ 4 by nlinarith [hy.2, sq_abs t, sq_nonneg y])
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hw : |a*W σ a v (q*y) (q*t)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha (errors hs ha hv hb hz).2 (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hh : |a*(q*t)*W σ a v (q*y) (q*t)| ≤ q * ‖model σ a v q y t‖ := by
    rw [mul_right_comm, abs_mul, abs_mul q, abs_of_pos hq]
    exact (mul_le_of_le_one_left (by positivity) hw).trans
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (model σ a v q y t)) hq.le)
  have hm := Complex.abs_im_le_norm (G σ a v (q*y) (q*t) q)
  rw [scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at hm
  have hm' : |-6*(σ*adjust σ a v (q*y)+q) + a*(q*t)*W σ a v (q*y) (q*t)| ≤
      q*‖model σ a v q y t‖ := by
    change |(G σ a v (q*y) (q*t) q).im| ≤ _
    rw [scale]
    exact hm
  rw [abs_le] at hh hm'
  rcases le_total 0 (σ*adjust σ a v (q*y)+q) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

private theorem slope_lower :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v y u : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      y ∈ Icc (0:ℝ) 4 → u ∈ Icc (0:ℝ) 4 →
      q * |u-y| ≤ 2 * |adjust (-1) a v (q*u) - adjust (-1) a v (q*y)| := by
  obtain ⟨δ,hδ,_,hd⟩ := uniform_derivative (-1)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity))] with q hq hq'
  change 0 < q at hq
  change q < δ/4 at hq'
  intro a v y u ha hv hy hu
  have hh (b : ℝ) (hb : b ∈ Icc (0:ℝ) δ) :=
    hd a v b ha hv (by rw [abs_of_nonneg hb.1]; exact hb.2)
  have hc : ContinuousOn (adjust (-1) a v) (Icc 0 δ) :=
    fun b hb => (hh b hb).1.continuousAt.continuousWithinAt
  have hm := (convex_Icc (0:ℝ) δ).mul_sub_le_image_sub_of_le_deriv hc
    (fun b hb => (hh b (interior_subset hb)).1.differentiableAt.differentiableWithinAt)
    (C := 1/2) (fun b hb => by
      obtain ⟨h,h'⟩ := hh b (interior_subset hb)
      rw [h.deriv]; exact h'.le)
  have hmem (x : ℝ) (hx : x ∈ Icc (0:ℝ) 4) : q*x ∈ Icc (0:ℝ) δ :=
    ⟨mul_nonneg hq.le hx.1, (mul_le_mul_of_nonneg_left hx.2 hq.le).trans (by linarith)⟩
  rcases le_total u y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hm _ (hmem u hu) _ (hmem y hy) (mul_le_mul_of_nonneg_left h hq.le),
      neg_le_abs (adjust (-1) a v (q*u) - adjust (-1) a v (q*y))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hm _ (hmem y hy) _ (hmem u hu) (mul_le_mul_of_nonneg_left h hq.le),
      le_abs_self (adjust (-1) a v (q*u) - adjust (-1) a v (q*y))]

def Center (σ a v q u : ℝ) : Prop :=
  u ∈ Icc (1/2:ℝ) 2 ∧ (σ = 1 ∧ u = 1 ∨ σ = -1 ∧ adjust (-1) a v (q*u) = q)

theorem centers (hs : σ = 1 ∨ σ = -1) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      ∃ u : ℝ, Center σ a v q u := by
  obtain ⟨ε,hε,_,he⟩ := minus
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with q hq hq'
  intro a v ha hv
  rcases hs with rfl|rfl
  · exact ⟨1,⟨by norm_num,by norm_num⟩,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu,_,hz⟩ := he a v q ha hv hq (le_of_lt hq')
  have h : disk u 0 := by
    refine ⟨by linarith [hu.1],?_⟩
    nlinarith [hu.1,hu.2]
  have hh := ((scale_zero hq).mp ((hz u 0 h).mpr ⟨rfl,rfl⟩)).2
  exact ⟨u,hu,.inr ⟨rfl,by linarith⟩⟩

theorem lower :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v σ u x t : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      Center σ a v q u → disk (u*x) t →
      (t^2+(1+σ*x)^2)/4 ≤ ‖model σ a v q (u*x) t‖^2 := by
  filter_upwards [slope_lower,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with q h hq hq'
  change 0 < q at hq
  change q < 1/16 at hq'
  intro a v σ u x t ha hv hu hx
  have hy : u*x ≤ 4 := by nlinarith [hx.2,sq_nonneg t]
  have hn := norm_lower (hu.2.imp And.left And.left) ha hv hq hq'.le hx
  have hr : |t| ≤ ‖model σ a v q (u*x) t‖ := Complex.abs_re_le_norm (model σ a v q (u*x) t)
  have h₀ : 0 ≤ x := nonneg_of_mul_nonneg_right hx.1 (by linarith [hu.1.1])
  have h₁ : 3 * |1+σ*x| ≤ 4 * ‖model σ a v q (u*x) t‖ := by
    apply le_of_mul_le_mul_left _ hq
    rcases hu with ⟨hu,⟨rfl,rfl⟩|⟨rfl,hc⟩⟩
    · simp only [one_mul] at hn hy ⊢
      have hb := (adjustment_range (.inl rfl) ha hv
        (show q*x ∈ Icc (0:ℝ) (1/4) from
          ⟨mul_nonneg hq.le h₀, (mul_le_mul hq'.le hy h₀ (by norm_num)).trans (by norm_num)⟩)).1
      rw [abs_of_nonneg (show 0 ≤ 1+x by positivity)]
      linarith [le_abs_self (adjust 1 a v (q*x)+q), mul_nonneg hq.le h₀]
    · have hl := h a v (u*x) u ha hv ⟨hx.1,hy⟩ ⟨by linarith [hu.1],by linarith [hu.2]⟩
      rw [hc, show u-u*x = u*(1+ -1*x) by ring, abs_mul,
        abs_of_pos (show 0 < u by linarith [hu.1])] at hl
      rw [show -1*adjust (-1) a v (q*(u*x))+q = q-adjust (-1) a v (q*(u*x)) by ring] at hn
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu.1 (abs_nonneg (1+ -1*x))) hq.le]
  nlinarith [sq_abs t, sq_abs (1+σ*x),
    pow_le_pow_left₀ (abs_nonneg _) hr 2, pow_le_pow_left₀ (by positivity) h₁ 2]

/-- A radial cutoff on the scaled half-disk, extended to the full plane.
The support condition need only hold for y ≥ 0. -/
structure Cutoff where
  val : ℝ × ℝ → ℂ
  cont : Continuous val
  bound : ∀ p, ‖val p‖ ≤ 1
  support : ∀ y t, 0 ≤ y → val (y,t) ≠ 0 → disk y t

def kernel (χ : Cutoff) (k w : ℂ) (σ a v q u : ℝ) (z : ℝ × ℝ) :=
  χ.val (u*z.1,z.2) * ((z.1:ℂ)^(w-1) * ((‖model σ a v q (u*z.1) z.2‖^2 : ℝ) : ℂ)^k)

theorem measurable (χ : Cutoff) (k w : ℂ) (σ a v q u : ℝ) :
    Measurable (kernel χ k w σ a v q u) := by
  have hc := χ.cont.measurable
  have he (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x*x + y*y := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  unfold kernel model
  simp_rw [he]
  unfold inside B W T TripleCone.slope denom root
  fun_prop

variable {k w : ℂ}

def dominating (k w : ℂ) (σ : ℝ) (z : ℝ × ℝ) :=
  (1/4:ℝ)^k.re * ‖scaledKernel k w 1 (fun x => 1+σ*x) z‖

theorem integrable_dominating (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hw : 0 < w.re)
    (ht : w.re < -2*k.re-1) : Integrable (dominating k w σ) halfPlane := by
  have hh := halfPlane_models hk hw ht (show (0:ℝ)<1 by norm_num)
  apply Integrable.const_mul
  apply Integrable.norm
  rcases hs with rfl|rfl
  · simpa only [one_mul] using hh.1.1
  · simpa only [neg_one_mul,← sub_eq_add_neg] using hh.2.1

theorem almost (σ : ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂halfPlane, 0 < z.1 ∧ 0 < z.2^2+(1+σ*z.1)^2 := by
  have hy : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0), 0 < y := ae_restrict_mem measurableSet_Ioi
  have ht : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  unfold halfPlane
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hy,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hz ht'
  exact ⟨hz, add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht') (sq_nonneg _)⟩

theorem bound (χ : Cutoff) (w : ℂ) (hk : k.re < 0) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v σ u : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      Center σ a v q u →
      ∀ᵐ z ∂halfPlane, ‖kernel χ k w σ a v q u z‖ ≤ dominating k w σ z := by
  filter_upwards [lower] with q hl
  intro a v σ u ha hv hu
  filter_upwards [almost σ] with z hz
  by_cases h : χ.val (u*z.1,z.2) = 0
  · simp only [kernel, h, zero_mul, norm_zero, dominating]
    positivity
  have hd := χ.support _ _ (mul_nonneg (by linarith [hu.1.1]) hz.1.le) h
  have hr := hl a v σ u z.1 z.2 ha hv hu hd
  have hp := Real.rpow_le_rpow_of_nonpos (div_pos hz.2 (by norm_num)) hr hk.le
  rw [div_eq_inv_mul, ← one_div, Real.mul_rpow (by norm_num) hz.2.le] at hp
  rw [kernel, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.bound _)).trans ?_
  simp only [dominating, scaledKernel, fibre, one_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_nonneg (sq_nonneg _) hk.ne,
    Complex.norm_cpow_eq_rpow_re_of_pos hz.2]
  rw [mul_left_comm ((1/4:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

/-- The displacement of the moving zero is O(q) uniformly. -/
theorem displacement (ha : |a| ≤ 1/48) (hv : v ∈ Icc (0:ℝ) 2)
    (hq : 0 < q) (hq' : q ≤ 1/16) (h : Center σ a v q u) :
    |u-1| ≤ 2*q := by
  rcases h with ⟨h,⟨rfl,rfl⟩|⟨rfl,he⟩⟩
  · simp; positivity
  have hu : 0 ≤ u := by linarith [h.1]
  have hb : |q*u| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hq.le hu)]
    exact (mul_le_mul hq' h.2 hu (by norm_num)).trans (by norm_num)
  have hg := adjustment (.inr rfl) ha hv hb
  rw [he, show q-q*u = -(q*(u-1)) by ring, abs_neg, abs_mul, abs_of_pos hq, mul_pow] at hg
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 13))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h.2 2) (sq_nonneg q))
    (by positivity) (by norm_num)
  apply le_of_mul_le_mul_left _ hq
  nlinarith

variable {A V U : ℝ → ℝ}

theorem tip (hA : ∀ᶠ q in 𝓝[>] (0:ℝ), |A q| ≤ 1/48)
    (hV : ∀ᶠ q in 𝓝[>] (0:ℝ), V q ∈ Icc (0:ℝ) 2)
    (hU : ∀ᶠ q in 𝓝[>] (0:ℝ), Center σ (A q) (V q) q (U q)) :
    Tendsto U (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh : Tendsto (fun q : ℝ => 2*q) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards [hA,hV,hU,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with q ha hv hu hq hq'
  rw [Real.dist_eq]
  exact displacement ha hv hq (le_of_lt hq') hu

/-- A moving choice of centers exists and converges to the identity. -/
theorem choose_center (hs : σ = 1 ∨ σ = -1)
    (hA : ∀ᶠ q in 𝓝[>] (0:ℝ), |A q| ≤ 1/48)
    (hV : ∀ᶠ q in 𝓝[>] (0:ℝ), V q ∈ Icc (0:ℝ) 2) :
    ∃ U : ℝ → ℝ, Tendsto U (𝓝[>] 0) (𝓝 1) ∧
      ∀ᶠ q in 𝓝[>] (0:ℝ), Center σ (A q) (V q) q (U q) := by
  classical
  let U (q : ℝ) := if h : ∃ u, Center σ (A q) (V q) q u then h.choose else 1
  have hh : ∀ᶠ q in 𝓝[>] (0:ℝ), Center σ (A q) (V q) q (U q) := by
    filter_upwards [hA,hV,centers hs] with q ha hv h
    have hu := h _ _ ha hv
    unfold U
    rw [dif_pos hu]
    exact hu.choose_spec
  exact ⟨U,tip hA hV hh,hh⟩

set_option maxHeartbeats 800000 in
theorem pointwise (χ : Cutoff) (k w : ℂ) (σ : ℝ)
    (hU : Tendsto U (𝓝[>] 0) (𝓝 1)) (ha : Tendsto A (𝓝[>] 0) (𝓝 a))
    (hv : Tendsto V (𝓝[>] 0) (𝓝 v)) (hf : a = 0 ∨ v = 0) :
    ∀ᵐ z ∂halfPlane, Tendsto
      (fun q => kernel χ k w σ (A q) (V q) q (U q) z) (𝓝[>] 0)
      (𝓝 (χ.val z * scaledKernel k w 6 (fun x => 1+σ*x) z)) := by
  filter_upwards [almost σ] with z hz
  have h : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun q => U q * z.1) (𝓝[>] 0) (𝓝 z.1) := by
    simpa using hU.mul (tendsto_const_nhds (x := z.1))
  have hi : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      inside σ p.1 p.2.1 p.2.2.1 p.2.2.2 z.2) (a,v,0,z.1) :=
    smooth_inside σ contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
      contDiffAt_snd.snd.snd contDiffAt_const rfl
  have hh : Tendsto (fun q => inside σ (A q) (V q) q (U q*z.1) z.2) (𝓝[>] 0)
      (𝓝 (inside σ a v 0 z.1 z.2)) :=
    hi.continuousAt.tendsto.comp (ha.prodMk_nhds (hv.prodMk_nhds (h.prodMk_nhds hy)))
  have hnorm : Tendsto (fun q => ‖model σ (A q) (V q) q (U q*z.1) z.2‖^2) (𝓝[>] 0)
      (𝓝 (z.2^2+(6*(1+σ*z.1))^2)) := by
    rw [← frozen _ a v _ _ hf]
    simp only [model, Complex.sq_norm, Complex.normSq_apply]
    exact tendsto_const_nhds.add (hh.mul hh)
  have hp : 0 < z.2^2+(6*(1+σ*z.1))^2 := by nlinarith [hz.2,sq_nonneg (1+σ*z.1)]
  have hc : Tendsto (fun q => χ.val (U q*z.1,z.2)) (𝓝[>] 0) (𝓝 (χ.val z)) :=
    (χ.cont.tendsto z).comp (hy.prodMk_nhds tendsto_const_nhds)
  exact hc.mul (tendsto_const_nhds.mul
    ((Complex.continuousAt_ofReal_cpow_const _ k (.inr hp.ne')).tendsto.comp hnorm))

/-- Ordinary convergence, including along paths through the corner. -/
theorem scaled_limit (χ : Cutoff) (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hv : Tendsto V (𝓝[>] 0) (𝓝 v))
    (hf : a=0 ∨ v=0) (hA : ∀ᶠ q in 𝓝[>] (0:ℝ), |A q| ≤ 1/48)
    (hV : ∀ᶠ q in 𝓝[>] (0:ℝ), V q ∈ Icc (0:ℝ) 2)
    (hU : ∀ᶠ q in 𝓝[>] (0:ℝ), Center σ (A q) (V q) q (U q)) :
    (∀ᶠ q in 𝓝[>] (0:ℝ), Integrable (kernel χ k w σ (A q) (V q) q (U q)) halfPlane) ∧
    Tendsto (fun q => ∫ z, kernel χ k w σ (A q) (V q) q (U q) z ∂halfPlane)
      (𝓝[>] 0) (𝓝 (∫ z, χ.val z * scaledKernel k w 6 (fun x => 1+σ*x) z ∂halfPlane)) := by
  have hd := integrable_dominating hs hk hw ht
  have hb : ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ᵐ z ∂halfPlane,
      ‖kernel χ k w σ (A q) (V q) q (U q) z‖ ≤ dominating k w σ z := by
    filter_upwards [hA,hV,hU,bound χ w (show k.re<0 by linarith)] with q h₁ h₂ h₃ h₄
    exact h₄ _ _ _ _ h₁ h₂ h₃
  have hm : ∀ᶠ q in 𝓝[>] 0,
      AEStronglyMeasurable (kernel χ k w σ (A q) (V q) q (U q)) halfPlane :=
    Eventually.of_forall fun _ => (measurable _ _ _ _ _ _ _ _).aestronglyMeasurable
  refine ⟨?_,tendsto_integral_filter_of_dominated_convergence _ hm hb hd
    (pointwise χ k w σ (tip hA hV hU) ha hv hf)⟩
  filter_upwards [hm,hb] with q h h'
  exact hd.mono' h h'

theorem unscale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ × ℝ → E} (hu : 0 < u) (hm : Measurable f)
    (hi : Integrable (fun z => f (u*z.1,z.2)) halfPlane) :
    Integrable f halfPlane ∧
    (∫ z, f z ∂halfPlane) = u • ∫ z, f (u*z.1,z.2) ∂halfPlane := by
  unfold halfPlane at *
  have h : Integrable f ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
    obtain ⟨h₁,h₂⟩ := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [h₁] with t h₁'
      have he := integrableOn_Ioi_comp_mul_left_iff (fun x => f (x,t)) 0 hu
      rw [mul_zero] at he
      exact he.mp h₁'
    · refine (h₂.const_mul u).congr (Eventually.of_forall fun t => ?_)
      have he := integral_comp_mul_left_Ioi (fun x => ‖f (x,t)‖) 0 hu
      rw [mul_zero,smul_eq_mul] at he
      simp only at he ⊢
      rw [he,mul_inv_cancel_left₀ hu.ne']
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h,integral_prod_symm _ hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  have he := integral_comp_mul_left_Ioi (fun x => f (x,t)) 0 hu
  rw [mul_zero] at he
  simp only at he ⊢
  rw [he,smul_inv_smul₀ hu.ne']

theorem undo_center (χ : Cutoff) (hu : 0 < u)
    (hi : Integrable (kernel χ k w σ a v q u) halfPlane) :
    Integrable (kernel χ k w σ a v q 1) halfPlane ∧
    (∫ z, kernel χ k w σ a v q 1 z ∂halfPlane) =
      (u:ℂ)^w * ∫ z, kernel χ k w σ a v q u z ∂halfPlane := by
  have he : (fun z : ℝ × ℝ => kernel χ k w σ a v q 1 (u*z.1,z.2)) =ᶠ[ae halfPlane]
      fun z => (u:ℂ)^(w-1) * kernel χ k w σ a v q u z := by
    filter_upwards [almost σ] with z hz
    simp only [kernel,one_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hu.le hz.1.le]
    ring
  obtain ⟨h,h'⟩ := unscale hu (measurable χ k w σ a v q 1) ((hi.const_mul _).congr he.symm)
  refine ⟨h,?_⟩
  have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [h',Complex.real_smul,integral_congr_ae he,integral_const_mul,Complex.cpow_sub _ _ hu',Complex.cpow_one]
  field_simp

/-- The actual scaled inner integral with a cutoff at either limiting face.
Both the integral before taking the limit and the limiting integral are
absolutely convergent. The two parameters can tend to the corner jointly. -/
theorem inner_limit (χ : Cutoff) (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hv : Tendsto V (𝓝[>] 0) (𝓝 v))
    (hf : a=0 ∨ v=0) (hA : ∀ᶠ q in 𝓝[>] (0:ℝ), |A q| ≤ 1/48)
    (hV : ∀ᶠ q in 𝓝[>] (0:ℝ), V q ∈ Icc (0:ℝ) 2) :
    (∀ᶠ q in 𝓝[>] (0:ℝ), Integrable (kernel χ k w σ (A q) (V q) q 1) halfPlane) ∧
    Integrable (fun z => χ.val z * scaledKernel k w 6 (fun x => 1+σ*x) z) halfPlane ∧
    Tendsto (fun q => ∫ z, kernel χ k w σ (A q) (V q) q 1 z ∂halfPlane)
      (𝓝[>] 0) (𝓝 (∫ z, χ.val z * scaledKernel k w 6 (fun x => 1+σ*x) z ∂halfPlane)) := by
  obtain ⟨U,hU,hc⟩ := choose_center hs hA hV
  obtain ⟨hi,hl⟩ := scaled_limit χ hs hk hw ht ha hv hf hA hV hc
  have he : ∀ᶠ q in 𝓝[>] 0, Integrable (kernel χ k w σ (A q) (V q) q 1) halfPlane ∧
      (∫ z, kernel χ k w σ (A q) (V q) q 1 z ∂halfPlane) =
        (U q:ℂ)^w * ∫ z, kernel χ k w σ (A q) (V q) q (U q) z ∂halfPlane := by
    filter_upwards [hc,hi] with q h h'
    exact undo_center χ (by linarith [h.1.1]) h'
  refine ⟨he.mono (fun q h => h.1),?_,?_⟩
  · have hd : Integrable (scaledKernel k w 6 (fun x => 1+σ*x)) halfPlane := by
      have hh := halfPlane_models hk hw ht (show (0:ℝ)<6 by norm_num)
      rcases hs with rfl|rfl
      · simpa only [one_mul] using hh.1.1
      · simpa only [neg_one_mul,← sub_eq_add_neg] using hh.2.1
    apply hd.mono (χ.cont.measurable.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.bound z)
  · have hu := (Complex.continuousAt_ofReal_cpow_const _ w (.inr one_ne_zero)).tendsto.comp hU
    have hh := hu.mul hl
    simp only [Complex.ofReal_one,Complex.one_cpow,one_mul] at hh
    exact hh.congr' (he.mono fun q h => h.2.symm)

end Cue.ConeMajorant
