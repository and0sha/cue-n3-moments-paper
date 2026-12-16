import Cue.ConeMajorant
import Cue.MixedTaylor

/-!
# Uniform amplitude estimates for the moving inner singularity

The Taylor coefficients below still integrate against the moving
kernel. The remainder estimate is uniform through the joint corner.
-/
noncomputable section
namespace Cue.ConeAmplitude

open ConeMajorant ConeInner Mellin MixedTaylor Set MeasureTheory Filter
open scoped Topology ContDiff

variable {k w : ℂ} {a v σ q u : ℝ}

theorem uniform_l1 (χ : Cutoff) (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      Integrable (kernel χ k w σ a v q 1) halfPlane ∧
      (∫ z, ‖kernel χ k w σ a v q 1 z‖ ∂halfPlane) ≤ C := by
  have hc : ContinuousOn (fun u : ℝ => (u:ℂ)^(w-1)) (Icc (1/2:ℝ) 2) := fun x hx =>
    (Complex.continuousAt_ofReal_cpow_const _ _ (.inr (show x ≠ 0 by linarith [hx.1]))).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  let g := fun z => M * dominating k w σ z
  have hg : Integrable g halfPlane := (integrable_dominating hs hk hw ht).const_mul _
  have hg₀ : ∀ z, 0 ≤ g z := by intro z; unfold g dominating; positivity
  refine ⟨2 * ∫ z, g z ∂halfPlane, mul_nonneg (by norm_num) (integral_nonneg hg₀), ?_⟩
  filter_upwards [centers hs, bound χ w (show k.re < 0 by linarith)] with q h₁ h₂
  intro a v ha hv
  obtain ⟨u,hu⟩ := h₁ a v ha hv
  have hu' : 0 < u := by linarith [hu.1.1]
  let f := kernel χ k w σ a v q 1
  have hf : Measurable f := ConeMajorant.measurable _ _ _ _ _ _ _ _
  have hi := (integrable_dominating hs hk hw ht).mono'
    (ConeMajorant.measurable χ k w σ a v q u).aestronglyMeasurable (h₂ _ _ _ _ ha hv hu)
  have hle : ∀ᵐ z ∂halfPlane, ‖f (u*z.1,z.2)‖ ≤ g z := by
    filter_upwards [almost σ, h₂ _ _ _ _ ha hv hu] with z hz hb
    have he : f (u*z.1,z.2) = (u:ℂ)^(w-1) * kernel χ k w σ a v q u z := by
      simp only [f,kernel,one_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hu'.le hz.1.le]
      ring
    rw [he,norm_mul]
    exact mul_le_mul ((hB u hu.1).trans (le_max_left _ _)) hb (norm_nonneg _) hM
  have hn : Integrable (fun z : ℝ × ℝ => ‖f (u*z.1,z.2)‖) halfPlane :=
    hg.mono' ((hf.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).norm.aestronglyMeasurable)
      (hle.mono fun z hz => by simpa using hz)
  have he := (unscale (f := fun z => ‖f z‖) hu' hf.norm hn).2
  refine ⟨(undo_center χ hu' hi).1,?_⟩
  change (∫ z, ‖f z‖ ∂halfPlane) ≤ _
  rw [he,smul_eq_mul]
  exact mul_le_mul hu.1.2 (integral_mono_ae hn hg hle)
    (integral_nonneg fun _ => norm_nonneg _) (by norm_num)

abbrev Space := ℝ × (ℝ × ℝ) × ℝ × ℝ
def e : Space := (1,0,0)
def atTip (a v : ℝ) (z : ℝ × ℝ) : Space := (0,(a,v),z)
def rest (G : Space → ℂ) (N : ℕ) (a v q : ℝ) (z : ℝ × ℝ) :=
  R e N q G (atTip a v z)

theorem amplitude_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a v q : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 → q ∈ Icc (0:ℝ) 1 →
      ∀ z : ℝ × ℝ, disk z.1 z.2 → ‖rest G N a v q z‖ ≤ M * q^N := by
  let K : Set Space := Icc (0:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 2) ×ˢ
    (Icc (0:ℝ) 4 ×ˢ Icc (-4:ℝ) 4)
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (smooth_iter hG e N).continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun a v q ha hv hq z hz =>
    R_bound hG e (atTip a v z) N hq.1 (le_max_right _ _) ?_⟩
  intro x hx
  refine (hB _ ?_).trans (le_max_left _ _)
  have ha' := abs_le.mp ha
  have hh : atTip a v z + x • e = (x,(a,v),z) := by simp [atTip,e]
  rw [hh]
  exact ⟨⟨hx.1,hx.2.trans hq.2⟩, ⟨⟨by linarith,by linarith⟩,hv⟩,
    ⟨hz.1,by nlinarith [hz.2,sq_nonneg z.2]⟩,by nlinarith [hz.2,sq_nonneg z.1],
    by nlinarith [hz.2,sq_nonneg z.1]⟩

theorem integrated {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (N : ℕ)
    (χ : Cutoff) (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ a v : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 →
      let f := fun z => kernel χ k w σ a v q 1 z * rest G N a v q z
      Integrable f halfPlane ∧ (∫ z, ‖f z‖ ∂halfPlane) ≤ C*q^N := by
  obtain ⟨M,hM,hb⟩ := amplitude_bound hG N
  obtain ⟨B,hB,hl⟩ := uniform_l1 χ hs hk hw ht
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with q hq hq₁ hq₂
  intro a v ha hv
  obtain ⟨hi,hc⟩ := hq a v ha hv
  let g := kernel χ k w σ a v q 1
  let f := fun z => g z * rest G N a v q z
  have hp : 0 ≤ q := le_of_lt hq₁
  have hd : ∀ᵐ z ∂halfPlane, ‖f z‖ ≤ ‖g z‖ * (M*q^N) := by
    filter_upwards [almost σ] with z hz
    by_cases h : χ.val z = 0
    · simp [f,g,kernel,h]
    rw [show f z = g z * rest G N a v q z from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hb a v q ha hv ⟨hp,le_of_lt hq₂⟩ z (χ.support _ _ hz.1.le h)) (norm_nonneg _)
  have hm : Continuous (rest G N a v q) :=
    (smooth_R hG e N q).continuous.comp (show Continuous (atTip a v) by unfold atTip; fun_prop)
  have hg := hi.norm.mul_const (M*q^N)
  have hf : Integrable f halfPlane := hg.mono'
    (hi.aestronglyMeasurable.mul hm.measurable.aestronglyMeasurable) hd
  refine ⟨hf,(integral_mono_ae hf.norm hg hd).trans ?_⟩
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Freezing a varying smooth amplitude whose value at q = 0 is
independent of the scaled integration variables. -/
theorem weighted_limit {A V : ℝ → ℝ} {G : Space → ℂ} (hG : ContDiff ℝ ∞ G)
    (h₀ : ∀ a v : ℝ, ∀ z : ℝ × ℝ, G (atTip a v z) = G (atTip a v 0))
    (χ : Cutoff) (hs : σ = 1 ∨ σ = -1)
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hv : Tendsto V (𝓝[>] 0) (𝓝 v))
    (hf : a=0 ∨ v=0) (hA : ∀ᶠ q in 𝓝[>] (0:ℝ), |A q| ≤ 1/48)
    (hV : ∀ᶠ q in 𝓝[>] (0:ℝ), V q ∈ Icc (0:ℝ) 2) :
    let H := fun q z => kernel χ k w σ (A q) (V q) q 1 z * G (q, (A q, V q), z)
    (∀ᶠ q in 𝓝[>] (0:ℝ), Integrable (H q) halfPlane) ∧
    Tendsto (fun q => ∫ z, H q z ∂halfPlane) (𝓝[>] 0)
      (𝓝 ((∫ z, χ.val z * scaledKernel k w 6 (fun x => 1+σ*x) z ∂halfPlane) * G (atTip a v 0))) := by
  intro H
  let K := fun q => kernel χ k w σ (A q) (V q) q 1
  let F := fun q z => K q z * rest G 1 (A q) (V q) q z
  let g := fun q => G (atTip (A q) (V q) 0)
  have he (q : ℝ) : H q = fun z => F q z + K q z * g q := by
    funext z
    have he₀ : atTip (A q) (V q) z + q • e = (q, (A q, V q), z) := by simp [atTip,e]
    simp only [H,F,g,K,rest,R,he₀,T,Finset.sum_range_one,coeff,Nat.factorial_zero,
      Nat.cast_one,div_one,pow_zero,one_mul,Function.iterate_zero_apply,h₀]
    ring
  obtain ⟨C,hC,hb⟩ := integrated hG 1 χ hs hk hw ht
  obtain ⟨hi,_,hl⟩ := inner_limit χ hs hk hw ht ha hv hf hA hV
  have hR : ∀ᶠ q in 𝓝[>] (0:ℝ), Integrable (F q) halfPlane ∧
      ‖∫ z, F q z ∂halfPlane‖ ≤ C*q := by
    filter_upwards [hb,hA,hV] with q h h₁ h₂
    obtain ⟨hi',hj⟩ := h _ _ h₁ h₂
    rw [pow_one] at hj
    exact ⟨hi',(norm_integral_le_integral_norm _).trans hj⟩
  have hr : Tendsto (fun q => ∫ z, F q z ∂halfPlane) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (hR.mono fun _ h => h.2)
    have hh : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := C)).mul hh
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (G (atTip a v 0))) :=
    (hG.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      ((ha.prodMk_nhds hv).prodMk_nhds tendsto_const_nhds))
  constructor
  · filter_upwards [hi,hR] with q h h'
    rw [he]
    exact h'.1.add (h.mul_const (g q))
  · have hh := hr.add (hl.mul hg)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hi,hR] with q h h'
    rw [he,integral_add h'.1 (h.mul_const (g q)),integral_mul_const]

end Cue.ConeAmplitude
