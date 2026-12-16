import Cue.WallRate

/-! # An improved Hölder range using the modulus of the derivative

Before squaring, the derivative is uniformly Lipschitz on the compact
exterior cylinder. Applying the two-point power estimate to the modulus
with exponent 2k only costs α/2 in the real part of the original exponent. -/
noncomputable section
namespace Cue.WallSharp
open MeasureTheory Set Filter Torus Physical WallSmooth WeylAE Complex Asymptotics
open ZeroLocus hiding B D weight
open scoped Topology ENNReal ContDiff

variable {k : ℂ} {α : ℝ}

def J (p : Point) := deriv (cubic p.2) (radius p.1:ℂ)

theorem smooth_J : ContDiff ℝ ∞ J := by
  unfold J
  simp_rw [fun a z => (cubic_deriv a z).deriv]
  have h : ContDiff ℝ ∞ (fun p : Point => ((radius p.1):ℂ)) :=
    ofRealCLM.contDiff.comp (smooth_radius.comp contDiff_fst)
  have hm : ContDiff ℝ ∞ (fun p : Point => ((0:ℝ),p.2)) := contDiff_const.prodMk contDiff_snd
  exact ((contDiff_const.mul (h.pow 2)).sub ((contDiff_const.mul h).mul
    (smooth_e₁.comp hm))).add (smooth_e₂.comp hm)

theorem energy {s : ℝ} (hs : 1 ≤ s) (a : Angles) : ‖J (s,a)‖^2 = B s a :=
  base_eq (by linarith) a

theorem power {s : ℝ} (hs : 1 ≤ s) (k : ℂ) (a : Angles) :
    weight k s a = (‖J (s,a)‖:ℂ)^(2*k) * D a := by
  rw [weight,← energy hs a]
  congr 1
  simpa using (Complex.cpow_mul_ofReal_nonneg (norm_nonneg (J (s,a))) (2:ℝ) k).symm

theorem driver : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a ∈ cube,
    |‖J (s,a)‖ - ‖J (t,a)‖| ≤ L * |s-t| := by
  have hc : Convex ℝ cube := by
    rw [WallCenter.cube_eq]
    exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨L,h⟩ := smooth_J.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (1:ℝ) 2).prod hc) (isCompact_Icc.prod cube_compact)
  refine ⟨L,by positivity,?_⟩
  intro s hs t ht a ha
  have hh := h.norm_sub_le (x := (s,a)) (y := (t,a)) ⟨hs,ha⟩ ⟨ht,ha⟩
  apply (abs_norm_sub_norm_le _ _).trans
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (abs_nonneg (s-t)),Real.norm_eq_abs] using hh

theorem powered (k : ℂ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a : Angles,
      ‖weight k s a - weight k t a‖ ≤ C * |‖J (s,a)‖ - ‖J (t,a)‖|^α *
        (‖weight (k-α/2) s a‖ + ‖weight (k-α/2) t a‖) := by
  obtain ⟨C,hC,h⟩ := WallPower.estimate (2*k) ha ha'
  refine ⟨C,hC,?_⟩
  intro s hs t ht a
  by_cases hz : B 1 a = 0
  · simp [weight,WallMonotone.regular a hz]
  have hp : 0 < B 1 a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have positive {u : ℝ} (hu : 1 ≤ u) : 0 < ‖J (u,a)‖ := by
    have h1 := hp.trans_le (WallMonotone.mono a le_rfl hu)
    rw [← energy hu] at h1
    exact lt_of_le_of_ne (norm_nonneg _) fun he => by rw [← he] at h1;norm_num at h1
  have hx := positive hs.1
  have hy := positive ht.1
  have he : (2*(k-α/2)).re = (2*k).re - α := by
    rw [mul_sub,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),sub_re,ofReal_re]
  simp only [power hs.1,power ht.1,← sub_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,
    norm_cpow_eq_rpow_re_of_pos hy,he,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _ hx hy) (norm_nonneg _)

theorem majorant (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < 2 * (k.re + 1)) :
    ∃ G : Angles → ℝ, IntegrableOn G cube ∧
      ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, ∀ a ∈ cube,
        ‖weight k s a - weight k t a‖ ≤ |s-t|^α * G a := by
  have hu : -1 < (k - α/2).re := by rw [sub_re,div_ofNat_re,ofReal_re]; linarith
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

theorem holder (hk : -1 < k.re) (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < 2 * (k.re + 1)) :
    ∃ C : ℝ, ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2,
      ‖original k s - original k t‖ ≤ C * |s-t|^α := by
  obtain ⟨G,hG,h⟩ := majorant ha ha' ha''
  refine ⟨‖normFactor‖ * ∫ a in cube, G a,?_⟩
  intro s hs t ht
  have hI := norm_integral_le_of_norm_le (f := fun a => weight k s a - weight k t a)
    (hG.const_mul (|s-t|^α)) ((ae_restrict_mem cube_compact.measurableSet).mono
      fun a ha => h s hs t ht a ha)
  rw [integral_sub (WallRate.integrable hk hs.1) (WallRate.integrable hk ht.1),integral_const_mul] at hI
  change ‖normFactor * (∫ a in cube, weight k s a) -
    normFactor * (∫ a in cube, weight k t a)‖ ≤ _
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring)

theorem rate (hk : -1 < k.re) (ha : 0 < α) (ha' : α ≤ 1) (ha'' : α < 2 * (k.re + 1)) :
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

end Cue.WallSharp
