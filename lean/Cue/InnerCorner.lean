import Cue.InnerAnalytic

/-!
# Integration of the inner Taylor remainder through the cone corner

We now specialize q to av and restore both q^d and the remaining Weyl
weight. Since -1 < Re d, one power of av already controls the corner
on the original half planes. The estimate includes both signs.
-/
noncomputable section
namespace Cue.InnerCorner

open InnerParameters InnerExpansion InnerFactor InnerMajorant InnerHolomorphic InnerAnalytic
open Set Filter MeasureTheory Mellin Cone
open scoped Topology ContDiff

variable {σ : ℝ} {K : Set Param} {H : Weight} {V : Set ℂ} {P : ℂ → Param}

def remainder (H : Weight) (σ : ℝ) (N : ℕ) (q : ℝ) (b : Z) (p : Param) :=
  value H σ q b p - ∑ j ∈ Finset.range N, (q:ℂ)^j * coeff H σ b j p

def weighted (H : Weight) (σ : ℝ) (N : ℕ) (p : Param) (b : Z) :=
  Outer.weighted (radial p.2 p.1) b.1 b.2
    (((b.1*b.2:ℝ):ℂ)^(d p.2 p.1) * remainder H σ N (b.1*b.2) b p)

theorem analytic_remainder (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p))
    (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    (ha : ∀ x, DifferentiableOn ℂ (fun w => H (P w,x)) V) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun w => remainder H σ N q b (P w)) V := by
  filter_upwards [analytic hH h hs hK hd ho hi hp ha] with q hq
  intro b hb N
  apply DifferentiableOn.analyticOnNhd _ ho
  exact (hq b hb).differentiableOn.sub (DifferentiableOn.fun_sum fun j _ =>
    (analytic_coeff hH h hs hK hd ho hi hp ha hb j).differentiableOn.const_mul ((q:ℂ)^j))

theorem measurable_coeff (hH : ContDiff ℝ ∞ H) (σ : ℝ) (p : Param) (j : ℕ) :
    Measurable (fun b => coeff H σ b j p) := by
  classical
  letI : SFinite halfPlane := by unfold halfPlane; infer_instance
  let W := envelope H p
  have hc : ContinuousOn (jet W σ p.1 p.2 j) box := by
    intro x hx
    have hg := InnerTaylor.iterAt (smooth_lift (smooth_envelope hH p) σ p.1 p.2 x hx.2.2) ((1,0) : Space) j
    exact (hg.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hm : Measurable (box.indicator (jet W σ p.1 p.2 j)) :=
    hc.measurable_piecewise continuousOn_const compact_box.measurableSet
  have hh : Measurable (fun x : Z × Z => pull σ x.1 x.2) := by
    unfold pull dir radius
    fun_prop
  have hf : Measurable (fun x : Z × Z => fixed σ p.1 p.2 x.2) := by
    unfold fixed scaledKernel fibre
    fun_prop
  have ht : Measurable (Function.uncurry (fun b => term W σ p.1 p.2 b j)) :=
    (hm.comp hh).mul hf
  exact (StronglyMeasurable.integral_prod_right (f := fun b => term W σ p.1 p.2 b j)
    (ν := halfPlane) ht.stronglyMeasurable).measurable.div_const _

theorem measurable_value (hH : ContDiff ℝ ∞ H) (σ : ℝ) (p : Param) :
    Measurable (fun b : Z => value H σ (b.1*b.2) b p) := by
  letI : SFinite halfPlane := by unfold halfPlane; infer_instance
  let F := fun b : Z => raw (envelope H p) σ p.1 p.2 (b.1*b.2) b
  have hm : Measurable (Function.uncurry F) := by
    have he (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x*x + y*y := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    unfold Function.uncurry F raw ConeInner.model
    simp_rw [he]
    apply Measurable.mul _ ((smooth_envelope hH p).continuous.measurable.comp
      ((measurable_fst.fst.mul measurable_fst.snd).prodMk measurable_id))
    unfold TripleCone.inside TripleCone.B TripleCone.W TripleCone.T
      TripleCone.slope TripleCone.denom TripleCone.root
    fun_prop
  exact (StronglyMeasurable.integral_prod_right (f := F) (ν := halfPlane)
    hm.stronglyMeasurable).measurable

theorem measurable_weighted (hH : ContDiff ℝ ∞ H) (σ : ℝ) (p : Param) (N : ℕ) :
    Measurable (weighted H σ N p) := by
  have hR : Measurable (fun b : Z => remainder H σ N (b.1*b.2) b p) := by
    apply (measurable_value hH σ p).sub
    exact Finset.measurable_fun_sum _ (fun j _ => Measurable.mul (by fun_prop) (measurable_coeff hH σ p j))
  unfold weighted Outer.weighted
  exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) hR)

theorem bound {p : Param} (hp : p ∈ Domain) {N : ℕ} (hN : 0 < N)
    {b : Z} (hb : b ∈ params) (ha : 0 < b.1) (hv : 0 < b.2)
    {C : ℝ} (hC : 0 ≤ C) (h : ‖remainder H σ N (b.1*b.2) b p‖ ≤ C*(b.1*b.2)^N) :
    ‖weighted H σ N p b‖ ≤ C := by
  have hq := mul_pos ha hv
  have hq' : b.1*b.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb.2.2 ha.le).trans (by linarith [hb.1.2])
  have ht : 0 ≤ (d p.2 p.1).re + (N:ℝ) := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    norm_num [d]
    linarith [hp.1,hp.2]
  have hr : 0 ≤ (radial p.2 p.1).re := by
    norm_num [radial]
    linarith [hp.1,hp.2]
  have hroot : Real.sqrt (b.2*(2-b.2)) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (b.2-1)])
  rw [weighted,Outer.weighted,norm_mul,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha,
    Complex.norm_cpow_eq_rpow_re_of_pos hq,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (by positivity) (mul_le_one₀
    (Real.rpow_le_one ha.le (by linarith [hb.1.2]) hr) (by positivity) hroot)).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hq]
  exact mul_le_of_le_one_right hC (Real.rpow_le_one hq.le hq' ht)

theorem integrate (hH : ContDiff ℝ ∞ H) (h : ∀ p ∈ K, Supported (envelope H p))
    (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    (ha : ∀ x, DifferentiableOn ℂ (fun w => H (P w,x)) V) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ L : ℝ in 𝓝[>] 0,
      (∀ p ∈ K, IntegrableOn (weighted H σ N p) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (fun w => ∫ b in Outer.corner L, weighted H σ N (P w) b) V := by
  obtain ⟨C,hC,he⟩ := InnerUniform.absolute hH h hs hK hd N
  have hα := analytic_remainder hH h hs hK hd ho hi hp ha
  obtain ⟨δ,hδ,hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (he.and hα)
  have hd' : 0 < δ/2 := half_pos hδ
  filter_upwards [Icc_mem_nhdsGT hd',Icc_mem_nhdsGT (show (0:ℝ) < 1/48 by norm_num)] with L hL hL'
  have hfin : IntegrableOn (fun _ => C) (Outer.corner L) := by
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hmem : ∀ᵐ b ∂volume.restrict (Outer.corner L), b ∈ Outer.corner L :=
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hb {b : Z} (hx : b ∈ Outer.corner L) : b ∈ params ∧ b.1*b.2 ∈ Ioc 0 δ :=
    ⟨⟨⟨by linarith [hx.1.1],hx.1.2.le.trans hL'.2⟩,hx.2.1.le,hx.2.2.le⟩,
      mul_pos hx.1.1 hx.2.1, (mul_le_mul_of_nonneg_left hx.2.2.le hx.1.1.le).trans
        (by linarith [hx.1.2,hL.2])⟩
  have hu : ∀ᵐ b ∂volume.restrict (Outer.corner L), ∀ p ∈ K, ‖weighted H σ N p b‖ ≤ C := by
    filter_upwards [hmem] with b hx
    obtain ⟨hB,hQ⟩ := hb hx
    intro p hP
    exact bound (hd hP) hN hB hx.1.1 hx.2.1 hC ((hq hQ).1 p hP b hB).2.2.2
  constructor
  · intro p hP
    exact hfin.mono' (measurable_weighted hH σ p N).aestronglyMeasurable
      (hu.mono fun _ hb' => hb' p hP)
  apply Outer.analytic_integral ho
    (fun w => (measurable_weighted hH σ (P w) N).aestronglyMeasurable) hfin _
    (hu.mono fun _ hb' w hw => hb' _ (hi hw))
  filter_upwards [hmem] with b hx
  obtain ⟨hB,hQ⟩ := hb hx
  have hr : DifferentiableOn ℂ (fun w => radial (P w).2 (P w).1) V :=
    ((hp.fst.const_mul 4).add (differentiableOn_const 8)).add hp.snd
  have ht : DifferentiableOn ℂ (fun w => d (P w).2 (P w).1) V :=
    (hp.snd.add (hp.fst.const_mul 2)).add (differentiableOn_const 1)
  exact ((hr.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.1.1.ne'))).mul
    (differentiableOn_const _)).mul ((ht.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hQ.1.ne'))).mul
      ((hq hQ).2 b hB N).differentiableOn)

end Cue.InnerCorner
