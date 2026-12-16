import Cue.IContNear

/-! # Uniform expansions of the endpoint-subtracted part -/
noncomputable section
namespace Cue.IContExpansion
open IContBase IContSplit IContActual IContNear InnerFactor MeasureTheory Set Filter
open scoped Topology ContDiff

def Uniform (K : Set ℂ) (f : ℝ → Z → ℂ → ℂ) (c : ℕ → Z → ℂ → ℂ) :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, ∀ w ∈ K,
    ‖f q b w - ∑ j ∈ Finset.range N, (q:ℂ)^j * c j b w‖ ≤ C*q^N

def jet (R : Y → ℂ) (j : ℕ) (b z : Z) :=
  (MixedTaylor.D ((1,0):Y))^[j] R (0,b,z) / (j.factorial : ℂ)

def coef (R : Y → ℂ) (j : ℕ) (b : Z) (w : ℂ) :=
  ∫ z in strip, weight w (jet R j b) z

variable {R : Y → ℂ} {K : Set ℂ} {b : Z} {q : ℝ} {w : ℂ}

theorem strip_measurable : MeasurableSet strip := measurableSet_Ioc.prod measurableSet_Icc

theorem int_power (hw : 0 < w.re) :
    IntegrableOn (fun z : Z => (z.1:ℂ)^(w-1)) strip := by
  have hp : IntegrableOn (fun y : ℝ => (y:ℂ)^(w-1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' (by
      rw [Complex.sub_re,Complex.one_re]; linarith)
  have hh : IntegrableOn (fun _ => (1:ℂ)) line :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [IntegrableOn,strip,Measure.volume_eq_prod,← Measure.prod_restrict]
  simpa only [mul_one] using Integrable.mul_prod hp hh

theorem int_weight {F : Z → ℂ} (h : ContinuousOn F slab) (hw : 0 < w.re) :
    IntegrableOn (weight w F) strip :=
  (int_power hw).mul_continuousOn_of_subset h strip_measurable
    (isCompact_Icc.prod isCompact_Icc) (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))

theorem eq (h : Smooth (row R q b)) (hw : 0 < w.re) :
    value R q b w = ∫ z in strip, weight w (row R q b) z := by
  have hc : ContinuousOn (row R q b) slab :=
    fun z hz => (h z hz.2).continuousAt.continuousWithinAt
  have hi := int_weight hc hw
  rw [Measure.volume_eq_prod] at hi
  rw [value,surface,Endpoint.ac_eq_raw (smooth_profile h) hw,Endpoint.raw,
    intervalIntegral.integral_of_le zero_le_one,Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    strip,setIntegral_prod _ hi]
  simp only [weight,integral_const_mul,profile]

theorem smooth_jets (h : Good R) (N : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      (∀ j : ℕ, ∀ b ∈ params, ContinuousOn (jet R j b) slab) ∧
      ∀ b ∈ params, ∀ z ∈ slab, ∀ q ∈ Icc 0 δ,
        ‖row R q b z - ∑ j ∈ Finset.range N, (q:ℂ)^j * jet R j b z‖ ≤ C*q^N := by
  obtain ⟨r,hr,hs⟩ := h.smooth
  have hc : IsCompact (params ×ˢ slab) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ,C,hδ,hC,hg,hT⟩ := InnerTaylor.uniform (F := R) hc
    (fun p hp => hs 0 ⟨le_rfl,hr.le⟩ p.1 hp.1 p.2 hp.2.2) N
  refine ⟨δ,C,hδ,hC,?_,?_⟩
  · intro j b hb
    exact ((hg j).comp (f := fun z => (b,z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hb,hz⟩)).div_const _
  intro b hb z hz q hq
  simpa only [row,jet,MixedTaylor.T,MixedTaylor.coeff,div_mul_eq_mul_div,mul_div_assoc] using
    hT (b,z) ⟨hb,hz⟩ q hq

theorem uniform (h : Good R) (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < w.re) :
    Uniform K (value R) (coef R) := by
  intro N
  by_cases hn : K.Nonempty
  case neg => exact ⟨0,le_rfl,Eventually.of_forall fun _ _ _ w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨s,hs,hle⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
  let g := fun z : Z => ‖(z.1:ℂ)^(s-1)‖
  have ig : IntegrableOn g strip := (int_power (hp s hs)).norm
  obtain ⟨δ,C,hδ,hC,hj,hT⟩ := smooth_jets h N
  have hn' : 0 ≤ ∫ z in strip, g z := integral_nonneg fun z => norm_nonneg _
  refine ⟨(∫ z in strip, g z)*C,mul_nonneg hn' hC,?_⟩
  filter_upwards [h.row_smooth,Icc_mem_nhdsGT hδ] with q hq hq'
  intro b hb w hw
  have ih : IntegrableOn (weight w (row R q b)) strip :=
    int_weight (fun z hz => (hq b hb z hz.2).continuousAt.continuousWithinAt) (hp w hw)
  have ij (j : ℕ) (_ : j ∈ Finset.range N) :=
    (int_weight (hj j b hb) (hp w hw)).const_mul ((q:ℂ)^j)
  rw [eq (hq b hb) (hp w hw)]
  simp_rw [coef,← integral_const_mul]
  rw [← integral_finset_sum _ ij,← integral_sub ih (integrable_finset_sum _ ij),mul_assoc,
    ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (ih.sub (integrable_finset_sum _ ij)).norm (ig.mul_const _)
  filter_upwards [ae_restrict_mem strip_measurable] with z hz
  have hx : z ∈ slab := ⟨Ioc_subset_Icc_self hz.1,hz.2⟩
  have hy : ‖(z.1:ℂ)^(w-1)‖ ≤ g z := by
    unfold g
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,Complex.norm_cpow_eq_rpow_re_of_pos hz.1.1,
      Complex.sub_re,Complex.sub_re]
    exact Real.rpow_le_rpow_of_exponent_ge hz.1.1 hz.1.2 (sub_le_sub_right (hle hw) _)
  simp only [weight,Pi.sub_apply]
  rw [show (∑ j ∈ Finset.range N, (q:ℂ)^j * ((z.1:ℂ)^(w-1) * jet R j b z)) =
      (z.1:ℂ)^(w-1) * ∑ j ∈ Finset.range N, (q:ℂ)^j * jet R j b z by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _,
    ← mul_sub,norm_mul]
  exact mul_le_mul hy (hT b hb z hx q hq') (norm_nonneg _) (norm_nonneg _)

def coeff : ℕ → (Y → ℂ) → ℕ → Z → ℂ → ℂ
  | 0,R => coef R
  | n+1,R => fun j b w => (-1/w)*coeff n (D R) j b (w+1)

def regular (w : ℂ) := ∀ n : ℕ, w + n ≠ 0

theorem uniform_subtracted (h : Good R) (hK : IsCompact K) (hr : ∀ w ∈ K, regular w)
    (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m) :
    Uniform K (value R) (coeff m R) := by
  induction m generalizing R K with
  | zero =>
    exact uniform h hK (fun w hw => by simpa using hp w hw)
  | succ n ih =>
    let shift (w : ℂ) := w+1
    have hc : IsCompact (shift '' K) := hK.image (continuous_id.add continuous_const)
    have he : ∀ v ∈ shift '' K, regular v := by
      rintro _ ⟨w,hw,rfl⟩ j
      simpa only [shift,Nat.cast_succ,add_assoc,add_comm (1:ℂ)] using hr w hw (j+1)
    have h₁ : ∀ v ∈ shift '' K, 0 < v.re + n := by
      rintro _ ⟨w,hw,rfl⟩
      have hh := hp w hw
      unfold shift
      rw [Complex.add_re,Complex.one_re]
      push_cast at hh
      linarith
    have hm : ContinuousOn (fun w : ℂ => -1/w) K :=
      continuousOn_const.div continuousOn_id (fun w hw => by simpa using hr w hw 0)
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hm
    intro N
    obtain ⟨C,hC,hc'⟩ := ih h.d hc he h₁ N
    refine ⟨max B 0*C,mul_nonneg (le_max_right _ _) hC,?_⟩
    filter_upwards [hc',h.parts] with q hq hq'
    intro b hb w hw
    have hx := hq b hb (shift w) (mem_image_of_mem _ hw)
    rw [hq' b hb w,coeff]
    dsimp only
    have hid (x : ℂ) : -x / w = -1/w * x := by ring
    rw [hid,show (∑ j ∈ Finset.range N, (q:ℂ)^j * (-1 / w * coeff n (D R) j b (w+1))) =
      (-1/w)* ∑ j ∈ Finset.range N, (q:ℂ)^j * coeff n (D R) j b (w+1) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _,
      ← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul ((hB w hw).trans (le_max_left _ _)) hx (norm_nonneg _) (le_max_right _ _)

end Cue.IContExpansion
