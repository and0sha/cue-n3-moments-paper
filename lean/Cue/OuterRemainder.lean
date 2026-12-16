import Cue.OuterAsymptotic

/-!
# Integration of the full outer error at q = av

The remainder here is the whole hyperbolic integral minus both families
of subtracted coefficients, including the omitted endpoint tails.
-/

noncomputable section
namespace Cue.OuterRemainder

open Filter MixedTaylor OuterFaces OuterAsymptotic Set Complex MeasureTheory Metric
open Cue.Cone (radial d)
open Cue.Outer (weighted corner)
open scoped ContDiff Topology

variable {G : Amplitude} {C δ L r : ℝ} {w₀ : ℂ} {Z : ℂ → ℂ}

private theorem measurable_endpoint (hf : ContDiff ℝ ∞ G) (u : Space) (m : ℕ)
    {b : ℝ} (hb : 0 < b) (z w : ℂ) :
    Measurable (fun x => endpoint (0,u) m 0 b z G (w,base x)) := by
  have hg : Continuous (fun x => (w,base x)) := by unfold base; fun_prop
  have hh : Continuous (fun y : (ℝ × ℝ) × ℝ => R (0,u) m y.2 G (w,base y.1)) := by
    apply Continuous.sub (hf.continuous.comp
      ((hg.comp continuous_fst).add (continuous_snd.smul continuous_const)))
    unfold T coeff
    exact continuous_finset_sum _ fun i _ =>
      (((continuous_ofReal.comp continuous_snd).pow _).div_const _).mul
        ((smooth_iter hf (0,u) i).continuous.comp (hg.comp continuous_fst))
  let H (x : ℝ × ℝ) (t : ℝ) := (t:ℂ)^(z-1) * R (0,u) m t G (w,base x)
  have hm : Measurable (Function.uncurry H) :=
    (show Measurable (fun y : (ℝ × ℝ) × ℝ => (y.2:ℂ)^(z-1)) by fun_prop).mul hh.measurable
  simp only [endpoint,J,intervalIntegral.integral_of_le hb.le]
  apply Measurable.add
  · exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 b))
      (f := H) hm.stronglyMeasurable).measurable
  · apply Continuous.measurable
    exact continuous_finset_sum _ fun i _ =>
      (continuous_const.mul ((smooth_iter hf (0,u) i).continuous.comp hg)).div_const _

private theorem measurable_expansion (hf : ContDiff ℝ ∞ G) (m n : ℕ)
    (hC : 0 < C) (hδ : 0 < δ) (z w : ℂ) :
    Measurable (fun x : ℝ × ℝ => OuterAsymptotic.expansion (0,eρ) (0,eξ) m n C δ
      (x.1*x.2) z G (w,base x)) := by
  unfold OuterAsymptotic.expansion A B
  apply Measurable.add
  · apply Finset.measurable_sum
    intro i _
    exact Measurable.mul (by fun_prop)
      ((measurable_endpoint (smooth_iter hf (0,eρ) i) eξ n (one_div_pos.mpr hC)
        (-(z+i)) w).div_const _)
  · apply Finset.measurable_sum
    intro j _
    exact Measurable.mul (by fun_prop)
      ((measurable_endpoint (smooth_iter hf (0,eξ) j) eρ m hδ (z-j) w).div_const _)

def main (G : Amplitude) (C δ : ℝ) (z w : ℂ) (x : ℝ × ℝ) :=
  ∫ t in Ioc (C * (x.1*x.2)) δ,
    (t:ℂ)^(z-1) * G ((w,base x) + t • ((0:ℂ),eρ) + (x.1*x.2/t) • ((0:ℂ),eξ))

private theorem measurable_main (hf : ContDiff ℝ ∞ G) (C δ : ℝ) (z w : ℂ) :
    Measurable (main G C δ z w) := by
  let H (x : ℝ × ℝ) (t : ℝ) :=
    (t:ℂ)^(z-1) * G ((w,base x) + t • ((0:ℂ),eρ) + (x.1*x.2/t) • ((0:ℂ),eξ))
  let F (x : ℝ × ℝ) := (Ioc (C*(x.1*x.2)) δ).indicator (H x)
  have hs : MeasurableSet {y : (ℝ × ℝ) × ℝ | y.2 ∈ Ioc (C * (y.1.1 * y.1.2)) δ} :=
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hh : Measurable (Function.uncurry H) := by
    have ht : Measurable (fun y : (ℝ × ℝ) × ℝ =>
        (w,base y.1) + y.2 • ((0:ℂ),eρ) + (y.1.1*y.1.2/y.2) • ((0:ℂ),eξ)) := by
      unfold base
      fun_prop
    exact (show Measurable (fun y : (ℝ × ℝ) × ℝ => (y.2:ℂ)^(z-1)) by fun_prop).mul
      (hf.continuous.measurable.comp ht)
  have hm : Measurable (Function.uncurry F) := hh.indicator hs
  have he : main G C δ z w = fun x => ∫ t, F x t := by
    funext x
    dsimp only [F, H, main]
    rw [integral_indicator measurableSet_Ioc]
  rw [he]
  exact (StronglyMeasurable.integral_prod_right (f := F) hm.stronglyMeasurable).measurable

private theorem analytic_main (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (hZ : Continuous Z) (hd : Differentiable ℂ Z)
    (x : ℝ × ℝ) (hlo : 0 < C*(x.1*x.2)) (δ : ℝ) :
    AnalyticOnNhd ℂ (fun w => main G C δ (Z w) w x) (ball w₀ r) := by
  let f (t : ℝ) := base x + t • eρ + (x.1*x.2/t) • eξ
  let H (w : ℂ) (t : ℝ) := (t:ℂ)^(Z w-1) * G (w,f t)
  have he (w : ℂ) : main G C δ (Z w) w x = ∫ t in Ioc (C*(x.1*x.2)) δ, H w t := by
    simp [main,H,f,Prod.mk_add_mk,Prod.smul_mk]
  let K := closedBall w₀ r ×ˢ Icc (C*(x.1*x.2)) δ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hH : ContinuousOn (Function.uncurry H) K := by
    have h : ∀ y ∈ K, 0 < y.2 := fun _ hy => hlo.trans_le hy.2.1
    have ht : ContinuousOn (fun y : ℂ × ℝ => f y.2) K := by
      unfold f
      refine (continuousOn_const.add (continuousOn_snd.smul continuousOn_const)).add ?_
      exact (continuousOn_const.div continuousOn_snd (fun y hy => (h y hy).ne')).smul
        continuousOn_const
    refine ContinuousOn.mul ?_ (hf.continuous.comp_continuousOn (continuousOn_fst.prodMk ht))
    apply continuousOn_of_forall_continuousAt
    intro y hy
    exact (continuousAt_ofReal_cpow y.2 (Z y.1-1) (.inr (h y hy).ne')).comp₂_of_eq
      continuousAt_snd ((hZ.continuousAt.comp continuousAt_fst).sub continuousAt_const) rfl
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hH
  have hg' : IntegrableOn (fun _ => B) (Ioc (C*(x.1*x.2)) δ) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Ioc_subset_Icc_self
  have hm : ∀ᵐ t ∂volume.restrict (Ioc (C*(x.1*x.2)) δ), t ∈ Ioc (C*(x.1*x.2)) δ :=
    ae_restrict_mem measurableSet_Ioc
  simp_rw [he]
  apply Outer.analytic_integral isOpen_ball _ hg'
  · filter_upwards [hm] with t ht
    exact (((hd.sub_const 1).const_cpow
      (.inl (ofReal_ne_zero.mpr (hlo.trans ht.1).ne'))).differentiableOn).mul (hg _)
  · filter_upwards [hm] with t ht w hw
    exact hB (w,t) ⟨ball_subset_closedBall hw,ht.1.le,ht.2⟩
  · intro w
    apply Measurable.aestronglyMeasurable
    have ht : Measurable f := by unfold f; fun_prop
    exact (show Measurable (fun t : ℝ => (t:ℂ)^(Z w-1)) by fun_prop).mul
      (hf.continuous.measurable.comp (measurable_const.prodMk ht))

def error (G : Amplitude) (m n : ℕ) (C δ : ℝ) (k w : ℂ) (x : ℝ × ℝ) :=
  main G C δ (d w k) w x -
    OuterAsymptotic.expansion (0,eρ) (0,eξ) m n C δ (x.1*x.2) (d w k) G (w,base x)

private theorem logarithm {q : ℝ} (hq : 0 < q) (h : q ≤ 1/2) :
    1 + |Real.log q| ≤ (1 + 1/Real.log 2) * |Real.log q| := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he := Real.log_le_log hq h
  rw [one_div, Real.log_inv] at he
  have hl : Real.log 2 ≤ |Real.log q| := by linarith [neg_le_abs (Real.log q)]
  have hh : 1 ≤ 1/Real.log 2 * |Real.log q| := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,one_mul]
    exact hl
  linarith

/-- Holomorphy near the specified parameter after integrating the complete
outer error over the two remaining variables of the cone chart. -/
theorem integrated (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (hr : 0 < r) (k : ℂ) (hd : ∀ i : ℤ, d w₀ k ≠ (i:ℂ))
    (hC : 1 ≤ C) (hL : C * (2*L) ≤ δ) (hL' : 2*L ≤ 1/2) (hδ : δ ≤ 1) (hδ' : 0 < δ) :
    ∀ N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      AnalyticAt ℂ (fun w => ∫ x in corner L,
        weighted (radial w k) x.1 x.2 (error G m n C δ k w x)) w₀ ∧
      ∀ᶠ w in 𝓝 w₀, IntegrableOn (fun x => weighted (radial w k) x.1 x.2
        (error G m n C δ k w x)) (corner L) := by
  intro N
  obtain ⟨P,hP⟩ := Outer.truncation_order k w₀ r
  let T := max P N
  have hb : Continuous base := by unfold base; fun_prop
  let K := base '' (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) 2)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hb
  have hZ : Differentiable ℂ (fun w => d w k) := by unfold d; fun_prop
  obtain ⟨s,hs,hs',m,n,hm,hn,hA,hB,M,hM,hbound⟩ :=
    analytic_asymptotic hf hg eρ eξ hK hC hδ hδ' T hr hZ.differentiableOn hd
  have hCp := zero_lt_one.trans_le hC
  refine ⟨m,n,(le_max_right _ _).trans hm,(le_max_right _ _).trans hn,?_⟩
  have hW : DifferentiableOn ℂ (fun w => radial w k) (ball w₀ s) := by unfold radial; fun_prop
  have hP' := fun z (hz : z ∈ ball w₀ s) =>
    hP T (le_max_left _ _) z (ball_subset_ball hs' hz)
  let B := M * (1 + 1/Real.log 2)
  have hB' : 0 ≤ B := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold B
    positivity
  have he : ∀ x ∈ corner L, ∀ w ∈ ball w₀ s,
      ‖error G m n C δ k w x‖ ≤
        B * (x.1*x.2)^((T:ℝ) + min 0 (d w k).re) * |Real.log (x.1*x.2)| := by
    intro x hx w hw
    have hq := mul_pos hx.1.1 hx.2.1
    have hq' : x.1*x.2 ≤ 2*L := by
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul hx.1.2.le hx.2.2.le hx.2.1.le (hx.1.1.trans hx.1.2).le
    have hqδ := (mul_le_mul_of_nonneg_left hq' hCp.le).trans hL
    have hx' : base x ∈ K :=
      ⟨x,⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩,rfl⟩
    have hh := hbound w hw _ hx' _ hq hqδ
    have hid : main G C δ (d w k) w x =
        OuterAsymptotic.integral (0,eρ) (0,eξ) C δ (x.1*x.2) (d w k) G (w,base x) := by
      rw [main,OuterAsymptotic.integral,J,intervalIntegral.integral_of_le hqδ]
    rw [error,hid]
    refine hh.trans ((mul_le_mul_of_nonneg_left (logarithm hq (hq'.trans hL'))
      (mul_nonneg hM (Real.rpow_nonneg hq.le _))).trans_eq ?_)
    unfold B
    ring
  have hm' : ∀ w, Measurable (error G m n C δ k w) := fun w =>
    (measurable_main hf C δ (d w k) w).sub
      (measurable_expansion hf m n hCp hδ' (d w k) w)
  constructor
  case right =>
    filter_upwards [ball_mem_nhds w₀ hs] with w hw
    have hfin : IntegrableOn (fun _ => B * 2^T) (corner L) := by
      apply IntegrableOn.mono_set _ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    have hmeas : Measurable (fun x => weighted (radial w k) x.1 x.2 (error G m n C δ k w x)) := by
      unfold weighted
      exact Measurable.mul (by fun_prop) (hm' w)
    apply hfin.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx
    have hq : x.1*x.2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx.2.2.le hx.1.1.le).trans (by linarith [hx.1.2])
    exact Outer.corner_bound hB' hx.1.1 (by linarith [hx.1.2]) hx.2.1 hx.2.2.le hq
      (hP' w hw).1 (hP' w hw).2 (he x hx w hw)
  suffices ha : AnalyticOnNhd ℂ (fun w => ∫ x in corner L,
      weighted (radial w k) x.1 x.2 (error G m n C δ k w x)) (ball w₀ s) from
    ha w₀ (mem_ball_self hs)
  refine Outer.corner_analytic (by linarith : 2*L ≤ 1) hB' isOpen_ball hW hP' hm' ?_ he
  · intro x hx
    have hq := mul_pos hx.1.1 hx.2.1
    have ha := analytic_main hf (fun p => (hg p).mono (ball_subset_ball hs'))
      hZ.continuous hZ x (mul_pos hCp hq) δ
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    unfold error OuterAsymptotic.expansion
    refine (ha w hw).differentiableAt.fun_sub (DifferentiableAt.fun_add
      (DifferentiableAt.fun_sum ?_) (DifferentiableAt.fun_sum ?_))
    · intro i hi
      exact (((hZ w).add_const (i:ℂ)).const_cpow (.inl (ofReal_ne_zero.mpr hq.ne'))).fun_mul
        ((hB (base x) i hi w hw).differentiableAt)
    · intro j hj
      exact ((hA (base x) j hj w hw).differentiableAt).const_mul _

end Cue.OuterRemainder
