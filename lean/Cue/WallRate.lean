import Cue.WallAbel
import Cue.WallPower
import Cue.WallCenter

/-! # Quantitative exterior trace for arbitrary complex k

For α in (0,1] and α < 1 + Re k the moment is Hölder of exponent α
on the entire exterior interval [1,2], including the wall. Multiplication
by the Weyl density allows the two-point power estimate to be dominated
by the trace estimate at exponent k−α. -/
noncomputable section
namespace Cue.WallRate
open MeasureTheory Set Filter Torus Physical WallSmooth WeylAE Complex Asymptotics
open ZeroLocus hiding B D weight
open scoped Topology ENNReal ContDiff

variable {k : ℂ} {α : ℝ}

theorem driver : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a ∈ cube,
    |B s a - B t a| ≤ L * |s-t| := by
  have hc : Convex ℝ cube := by
    rw [WallCenter.cube_eq]
    exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨L,h⟩ := smooth_base.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (1:ℝ) 2).prod hc) (isCompact_Icc.prod cube_compact)
  refine ⟨L,by positivity,?_⟩
  intro s hs t ht a ha
  have hh := h.norm_sub_le (x := (s,a)) (y := (t,a)) ⟨hs,ha⟩ ⟨ht,ha⟩
  rw [base_eq (by linarith [hs.1]),base_eq (by linarith [ht.1]),Real.norm_eq_abs] at hh
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (abs_nonneg (s-t)),Real.norm_eq_abs] using hh

theorem powered (k : ℂ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a : Angles,
      ‖weight k s a - weight k t a‖ ≤ C * |B s a - B t a|^α *
        (‖weight (k-α) s a‖ + ‖weight (k-α) t a‖) := by
  obtain ⟨C,hC,h⟩ := WallPower.estimate k ha ha'
  refine ⟨C,hC,?_⟩
  intro s hs t ht a
  by_cases hz : B 1 a = 0
  · simp [weight,WallMonotone.regular a hz]
  have hp : 0 < B 1 a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have hx := hp.trans_le (WallMonotone.mono a le_rfl hs.1)
  have hy := hp.trans_le (WallMonotone.mono a le_rfl ht.1)
  simp only [weight,← sub_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,
    norm_cpow_eq_rpow_re_of_pos hy,sub_re,ofReal_re,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _ hx hy) (norm_nonneg _)

theorem majorant (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < k.re + 1) :
    ∃ G : Angles → ℝ, IntegrableOn G cube ∧
      ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a ∈ cube,
        ‖weight k s a - weight k t a‖ ≤ |s-t|^α * G a := by
  have hu : -1 < (k - α).re := by rw [sub_re,ofReal_re]; linarith
  obtain ⟨L,hL,hl⟩ := driver
  obtain ⟨C,hC,hc⟩ := powered k ha ha'
  obtain ⟨g,hg,h⟩ := WallTrace.dominated WallAbel.bound hu
  refine ⟨_,(hg.add hg).const_mul (C*L^α),?_⟩
  intro s hs t ht a hmem
  have hpow := Real.rpow_le_rpow (abs_nonneg _) (hl s hs t ht a hmem) ha.le
  rw [Real.mul_rpow hL (abs_nonneg _)] at hpow
  refine (hc s hs t ht a).trans ?_
  calc
    _ ≤ C * (L^α * |s-t|^α) * (g a + g a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le)
        (add_le_add (h s hs a hmem) (h t ht a hmem)) (by positivity) (by positivity)
    _ = _ := by rw [Pi.add_apply];ring

theorem integrable (hk : -1 < k.re) {s : ℝ} (hs : 1 ≤ s) :
    IntegrableOn (weight k s) cube := by
  rcases hs.eq_or_lt with rfl | hs'
  · exact WallTrace.integrable WallAbel.bound hk
  · exact WallTrace.exterior k hs'

theorem holder (hk : -1 < k.re) (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < k.re + 1) :
    ∃ C : ℝ, ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2,
      ‖original k s - original k t‖ ≤ C * |s-t|^α := by
  obtain ⟨G,hG,h⟩ := majorant ha ha' ha''
  refine ⟨‖normFactor‖ * ∫ a in cube, G a,?_⟩
  intro s hs t ht
  have hI := norm_integral_le_of_norm_le (f := fun a => weight k s a - weight k t a)
    (hG.const_mul (|s-t|^α)) ((ae_restrict_mem cube_compact.measurableSet).mono
      fun a ha => h s hs t ht a ha)
  rw [integral_sub (integrable hk hs.1) (integrable hk ht.1),integral_const_mul] at hI
  change ‖normFactor * (∫ a in cube, weight k s a) -
    normFactor * (∫ a in cube, weight k t a)‖ ≤ _
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring)

theorem rate (hk : -1 < k.re) (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < k.re + 1) :
    (fun t : ℝ => original k (1+t) - original k 1) =O[𝓝[>] 0] fun t => t^α := by
  obtain ⟨C,h⟩ := holder hk ha ha' ha''
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t < 1 := ht'
  have he := h (1+t) ⟨by linarith,by linarith⟩ 1 (by simp)
  simpa only [add_sub_cancel_left,abs_of_pos ht₀,Real.norm_of_nonneg
    (Real.rpow_nonneg ht₀.le α)] using he

end Cue.WallRate
