import Cue.OuterFaces

/-!
# Local expansion to arbitrary order with a uniform error

The outer hyperbolic integral has a regular family of terms q^j and
a scaled family q^(d+i). Off the collisions d ∈ ℤ, every prescribed
error order is attained uniformly for d near a fixed d₀ and over a
compact set of auxiliary parameters. The coefficients use Taylor
subtraction all the way to zero, with no moving cutoffs.
-/

noncomputable section
namespace Cue.OuterAsymptotic

open MixedTaylor OuterFaces Set Complex MeasureTheory Filter Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℂ} {K : Set E} {C δ : ℝ}

def integral (u v : E) (C δ q : ℝ) (d : ℂ) (F : E → ℂ) (p : E) :=
  J (C*q) δ d (fun r => F (p + r • u + (q/r) • v))

def A (u v : E) (m j : ℕ) (δ : ℝ) (d : ℂ) (F : E → ℂ) (p : E) :=
  endpoint u m 0 δ (d-j) ((D v)^[j] F) p / j.factorial

def B (u v : E) (n i : ℕ) (C : ℝ) (d : ℂ) (F : E → ℂ) (p : E) :=
  endpoint v n 0 (1/C) (-(d+i)) ((D u)^[i] F) p / i.factorial

def expansion (u v : E) (m n : ℕ) (C δ q : ℝ) (d : ℂ) (F : E → ℂ) (p : E) :=
  (∑ i ∈ Finset.range m, (q:ℂ)^(d+i) * B u v n i C d F p) +
  (∑ j ∈ Finset.range n, (q:ℂ)^j * A u v m j δ d F p)

private theorem mixed_error (hf : ContDiff ℝ ∞ F) (u v : E) (hK : IsCompact K)
    (hC : 1 ≤ C) (hδ : δ ≤ 1) {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ q : ℝ, 0 < q → C*q ≤ δ → ∀ d : ℂ,
      ‖J (C*q) δ d (fun r => MixedTaylor.mixed u v m n r (q/r) F p)‖ ≤
        M * q ^ ((N:ℝ) + min 0 d.re) * |Real.log q| := by
  obtain ⟨M,hM,hb⟩ := uniform hf u v m n hK δ (1/C)
  refine ⟨M,hM,?_⟩
  intro p hp q hq hq' d
  have hCp := zero_lt_one.trans_le hC
  have hc : Continuous (fun y : ℝ × ℝ => MixedTaylor.mixed u v m n y.1 y.2 F p) :=
    continuous_mixed hf u v m n continuous_const continuous_fst continuous_snd
  have hpath : ContinuousOn (fun x : ℝ => (x,q/x)) (Icc (C*q) δ) := by
    apply ContinuousOn.prodMk continuousOn_id
    exact continuousOn_const.div continuousOn_id
      (fun _ hx => ((mul_pos hCp hq).trans_le hx.1).ne')
  have h := hc.comp_continuousOn hpath
  have hb' (x : ℝ) (hx : x ∈ Icc 0 δ) (y : ℝ) (hy : y ∈ Icc 0 (1/C)) :
      ‖MixedTaylor.mixed u v m n x y F p‖ ≤ M * x^N * y^N := by
    have h₁ : x^m ≤ x^N := pow_le_pow_of_le_one hx.1 (hx.2.trans hδ) hm
    have h₂ : y^n ≤ y^N :=
      pow_le_pow_of_le_one hy.1 (hy.2.trans ((div_le_iff₀ hCp).mpr (by simpa))) hn
    exact (hb p hp x hx y hy).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hM) h₂ (pow_nonneg hy.1 _)
        (mul_nonneg hM (pow_nonneg hx.1 _)))
  exact (Outer.remainder hC hq hq' hδ hM d N (fun x y => MixedTaylor.mixed u v m n x y F p)
    h hb').2

private theorem div_bound {z y f : ℂ} (n : ℕ) :
    ‖z * (y / n.factorial) - z / n.factorial * f‖ ≤ ‖z * (y-f)‖ := by
  rw [show z * (y / n.factorial) - z / n.factorial * f = z * (y-f) / n.factorial by ring,
    norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos n)

private theorem bound_sum {m : ℕ} {f g : ℕ → ℂ} {b : ℕ → ℝ} {t : ℝ}
    (h : ∀ i ∈ Finset.range m, ‖f i - g i‖ ≤ b i * t) :
    ‖(∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range m, g i‖ ≤
      (∑ i ∈ Finset.range m, b i) * t := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

private theorem abs_error {a b c d e : ℂ} {x y z t l : ℝ} (h₁ : ‖a-c‖ ≤ x*t)
    (h₂ : ‖b-d‖ ≤ y*t) (h₃ : ‖e‖ ≤ z*t*l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    ‖c + d + e - (a+b)‖ ≤ (x+y+z)*t*(1+l) := by
  rw [show c + d + e - (a+b) = (c-a)+(d-b)+e by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (show ‖c-a‖+‖d-b‖ ≤ x*t+y*t from ?_)) h₃).trans ?_
  · rw [norm_sub_rev c a, norm_sub_rev d b]
    exact add_le_add h₁ h₂
  · have hz' := add_nonneg (mul_nonneg hz ht) (mul_nonneg (mul_nonneg (add_nonneg hx hy) ht) hl)
    linarith

/-- No overlap collision and absolute convergence after subtraction
for every member of both families. -/
def Admissible (m n : ℕ) (d : ℂ) :=
  (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n, d + (i:ℂ) - j ≠ 0) ∧
  (∀ j ∈ Finset.range n, 1/4 ≤ (d-(j:ℂ)).re + m) ∧
  (∀ i ∈ Finset.range m, 1/4 ≤ (-(d+(i:ℂ))).re + n)

/-- Two finite families to any error order N. Both lengths and the
constant are uniform on a neighborhood of d₀ and all base points in K.
The lengths can differ, so both endpoint tails converge separately. -/
theorem asymptotic (hf : ContDiff ℝ ∞ F) (u v : E) (hK : IsCompact K)
    (hC : 1 ≤ C) (hδ : δ ≤ 1) (hδ' : 0 < δ) (N : ℕ) (d₀ : ℂ)
    (hd₀ : ∀ i : ℤ, d₀ ≠ (i:ℂ)) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ d in 𝓝 d₀, Admissible m n d ∧ ∀ p ∈ K, ∀ q : ℝ, 0 < q → C*q ≤ δ →
        ‖integral u v C δ q d F p - expansion u v m n C δ q d F p‖ ≤
          M * q^((N:ℝ) + min 0 d.re) * (1 + |Real.log q|) := by
  obtain ⟨m,n,hm,hn,he⟩ := orders d₀ N
  choose α ha hα using fun j => regular_tail (smooth_iter hf v j) u m n j hK hC δ
  choose β hb hβ using fun i => scaled_tail (smooth_iter hf u i) v m n i hK hδ hδ' C
  obtain ⟨L,hL,hr⟩ := mixed_error hf u v hK hC hδ hm hn
  have hs : 0 ≤ ∑ i ∈ Finset.range m, β i := Finset.sum_nonneg fun i _ => hb i
  have ht : 0 ≤ ∑ j ∈ Finset.range n, α j := Finset.sum_nonneg fun j _ => ha j
  refine ⟨m,n,hm,hn,_,add_nonneg (add_nonneg hs ht) hL,?_⟩
  have hne : ∀ᶠ d in 𝓝 d₀, ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
      d + (i:ℂ) - j ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro i _
    apply (eventually_all_finset _).mpr
    intro j _
    have h : d₀ ≠ (j:ℂ) - i := by simpa using hd₀ (j-i : ℤ)
    filter_upwards [eventually_ne_nhds h] with d hd
    exact fun hh => hd (by linear_combination hh)
  filter_upwards [hne, ball_mem_nhds d₀ (by norm_num : (0:ℝ)<1/4)] with d hd hd'
  refine ⟨⟨hd, fun j hj => ((he d hd').1 j hj).1, fun i hi => ((he d hd').2 i hi).1⟩,?_⟩
  intro p hp q hq hq'
  have hCp := zero_lt_one.trans_le hC
  have hq₁ := (le_mul_of_one_le_left hq.le hC).trans (hq'.trans hδ)
  have hq₂ : q/δ ≤ 1/C := by rw [div_le_div_iff₀ hδ' hCp,one_mul,mul_comm]; exact hq'
  have hu : q^n ≤ q^((N:ℝ) + min 0 d.re) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq₁ (by
      linarith [min_le_left (0:ℝ) d.re, show (N:ℝ) ≤ n by exact_mod_cast hn])
  have hv : q^(d.re + m) ≤ q^((N:ℝ) + min 0 d.re) :=
    Real.rpow_le_rpow_of_exponent_ge hq hq₁ (by
      linarith [min_le_right (0:ℝ) d.re, show (N:ℝ) ≤ m by exact_mod_cast hm])
  rw [integral, expansion, decomposition hf u v p m n hCp hq hq' d hd]
  refine abs_error ?_ ?_ (hr p hp q hq hq' d) hs ht hL (Real.rpow_nonneg hq.le _) (abs_nonneg _)
  · apply bound_sum
    intro i hi
    have h := (he d hd').2 i hi
    exact (div_bound i).trans ((hβ i p hp q hq hq₂ d h.1 h.2).trans
      (mul_le_mul_of_nonneg_left hu (hb i)))
  · apply bound_sum
    intro j hj
    have h := (he d hd').1 j hj
    exact (div_bound j).trans ((hα j p hp q hq hq' d h.1 h.2).trans
      (mul_le_mul_of_nonneg_left hv (ha j)))

section Holomorphic

variable {G : ℂ × E → ℂ} {w₀ : ℂ} {r b : ℝ} {Z : ℂ → ℂ}

private theorem analytic_integral (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (v p : E) (m : ℕ) (hb : 0 < b) (hb' : b ≤ 1)
    (hZ : DifferentiableOn ℂ Z (ball w₀ r))
    (he : ∀ w ∈ ball w₀ r, 1/4 ≤ (Z w).re + m) :
    AnalyticOnNhd ℂ (fun w => J 0 b (Z w) (fun x => R (0,v) m x G (w,p))) (ball w₀ r) := by
  let L := closedBall w₀ r ×ˢ Icc (0:ℝ) b
  let g (y : ℂ × ℝ) := (y.1,p) + y.2 • ((0:ℂ),v)
  have hc : Continuous g := by unfold g; fun_prop
  have hL : IsCompact L := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn
    (((smooth_iter hf (0,v) m).continuous.comp hc).continuousOn)
  let H := max M 0
  have hH : 0 ≤ H := le_max_right _ _
  have hbound : IntegrableOn (fun x : ℝ => H * x ^ (1/4-1:ℝ)) (Ioc 0 b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 1/4-1)).const_mul _
  have hm : ∀ᵐ x ∂volume.restrict (Ioc 0 b), x ∈ Ioc 0 b :=
    ae_restrict_mem measurableSet_Ioc
  simp only [J, intervalIntegral.integral_of_le hb.le]
  apply Outer.analytic_integral isOpen_ball _ hbound
  · filter_upwards [hm] with x hx w hw
    have h₁ := hZ.differentiableAt (isOpen_ball.mem_nhds hw)
    have h₂ := parameter_R hf (fun y => (hg y).differentiableAt (isOpen_ball.mem_nhds hw)) v m x p
    exact (((h₁.sub_const 1).const_cpow (.inl (ofReal_ne_zero.mpr hx.1.ne'))).mul
      h₂).differentiableWithinAt
  · filter_upwards [hm] with x hx w hw
    have hR : ‖R (0,v) m x G (w,p)‖ ≤ H * x^m := by
      refine R_bound hf (0,v) (w,p) m hx.1.le hH ?_
      intro y hy
      exact (hM (w,y) ⟨ball_subset_closedBall hw,hy.1,hy.2.trans hx.2⟩).trans
        (le_max_left _ _)
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,sub_re,one_re]
    refine (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hx.1.le _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hx.1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx.1
      (hx.2.trans hb') (by linarith [he w hw])) hH
  · intro w
    have hR : Continuous (fun x => R (0,v) m x G (w,p)) := by
      apply Continuous.sub (hf.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
      unfold T coeff
      exact continuous_finset_sum _ fun i _ =>
        ((continuous_ofReal.pow _).div_const _).mul continuous_const
    exact (show Measurable (fun x : ℝ => (x:ℂ)^(Z w-1)) by fun_prop).mul hR.measurable
      |>.aestronglyMeasurable

/-- Holomorphy of a Taylor-subtracted endpoint with a moving exponent
and an amplitude depending jointly on the Mellin and spatial variables. -/
theorem analytic_endpoint (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (v p : E) (m : ℕ) (hb : 0 < b) (hb' : b ≤ 1)
    (hZ : DifferentiableOn ℂ Z (ball w₀ r))
    (he : ∀ w ∈ ball w₀ r, 1/4 ≤ (Z w).re + m)
    (hne : ∀ w ∈ ball w₀ r, ∀ i ∈ Finset.range m, Z w + (i:ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (fun w => endpoint (0,v) m 0 b (Z w) G (w,p)) (ball w₀ r) := by
  have ha := analytic_integral hf hg v p m hb hb' hZ he
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  unfold endpoint
  refine (ha w hw).differentiableAt.fun_add (DifferentiableAt.fun_sum ?_)
  intro i hi
  have hd := (hZ.differentiableAt (isOpen_ball.mem_nhds hw)).add_const (i:ℂ)
  have hi' := parameter_iter hf (fun y => (hg y).differentiableAt
    (isOpen_ball.mem_nhds hw)) v i p
  exact ((hd.const_cpow (.inl (ofReal_ne_zero.mpr hb.ne'))).fun_mul hi').fun_div
    (hd.const_mul _) (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
      (hne w hw i hi))


/-- On an admissible disk each of the coefficients is holomorphic,
including when the underlying amplitude depends on the parameter. -/
theorem analytic_faces (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (u v p : E) (m n : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hC : 1 ≤ C)
    (hZ : DifferentiableOn ℂ Z (ball w₀ r))
    (he : ∀ w ∈ ball w₀ r, Admissible m n (Z w)) :
    (∀ j ∈ Finset.range n, AnalyticOnNhd ℂ
      (fun w => A (0,u) (0,v) m j δ (Z w) G (w,p)) (ball w₀ r)) ∧
    (∀ i ∈ Finset.range m, AnalyticOnNhd ℂ
      (fun w => B (0,u) (0,v) n i C (Z w) G (w,p)) (ball w₀ r)) := by
  have hjet (e : E) (i : ℕ) (x : E) :
      DifferentiableOn ℂ (fun w => (D (0,e))^[i] G (w,x)) (ball w₀ r) := by
    intro w hw
    exact (parameter_iter hf (fun y => (hg y).differentiableAt (isOpen_ball.mem_nhds hw))
      e i x).differentiableWithinAt
  constructor
  · intro j hj w hw
    have ha := analytic_endpoint (smooth_iter hf (0,v) j) (hjet v j) u p m hδ hδ'
      (Z := fun w => Z w - j) (hZ.sub_const _) (fun t ht => (he t ht).2.1 j hj)
      (fun t ht i hi hh => (he t ht).1 i hi j hj (by linear_combination hh))
    exact (ha w hw).div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro i hi w hw
    have hCp := zero_lt_one.trans_le hC
    have ha := analytic_endpoint (smooth_iter hf (0,u) i) (hjet u i) v p n
      (one_div_pos.mpr hCp) ((div_le_iff₀ hCp).mpr (by simpa))
      (Z := fun w => -(Z w + i)) (hZ.add_const _).neg (fun t ht => (he t ht).2.2 i hi)
      (fun t ht j hj hh => (he t ht).1 i hi j hj (by linear_combination -hh))
    exact (ha w hw).div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Uniform outer expansion for a Mellin-dependent amplitude. On a common
disk the coefficients are holomorphic in w and the error estimate holds
simultaneously for every w, every base point and all admissible q.
Taking Z w = w + 2k + 1 gives the moving exponent of §4.3. -/
theorem analytic_asymptotic (hf : ContDiff ℝ ∞ G)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => G (w,x)) (ball w₀ r))
    (u v : E) (hK : IsCompact K) (hC : 1 ≤ C) (hδ : δ ≤ 1) (hδ' : 0 < δ)
    (N : ℕ) (hr : 0 < r) (hZ : DifferentiableOn ℂ Z (ball w₀ r))
    (hd : ∀ i : ℤ, Z w₀ ≠ (i:ℂ)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      (∀ p : E, ∀ j ∈ Finset.range n, AnalyticOnNhd ℂ
        (fun w => A (0,u) (0,v) m j δ (Z w) G (w,p)) (ball w₀ s)) ∧
      (∀ p : E, ∀ i ∈ Finset.range m, AnalyticOnNhd ℂ
        (fun w => B (0,u) (0,v) n i C (Z w) G (w,p)) (ball w₀ s)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ ball w₀ s, ∀ p ∈ K, ∀ q : ℝ, 0 < q → C*q ≤ δ →
        ‖integral (0,u) (0,v) C δ q (Z w) G (w,p) -
          expansion (0,u) (0,v) m n C δ q (Z w) G (w,p)‖ ≤
          M * q^((N:ℝ) + min 0 (Z w).re) * (1 + |Real.log q|) := by
  obtain ⟨m,n,hm,hn,M,hM,he⟩ := asymptotic hf (0,u) (0,v)
    ((isCompact_closedBall w₀ r).prod hK) hC hδ hδ' N (Z w₀) hd
  have hz := hZ.continuousOn.continuousAt (ball_mem_nhds w₀ hr)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hz.tendsto.eventually he)
  let s := min ε r
  have hs : s ≤ r := min_le_right _ _
  have hb : ball w₀ s ⊆ ball w₀ r := ball_subset_ball hs
  have ha : ball w₀ s ⊆ ball w₀ ε := ball_subset_ball (min_le_left _ _)
  have hface (p : E) := analytic_faces hf (fun x => (hg x).mono hb)
    u v p m n hδ' hδ hC (hZ.mono hb) (fun w hw => (hsub (ha hw)).1)
  refine ⟨s,lt_min hε hr,hs,m,n,hm,hn,fun p => (hface p).1,fun p => (hface p).2,M,hM,?_⟩
  intro w hw p hp
  exact (hsub (ha hw)).2 (w,p) ⟨ball_subset_closedBall (hb hw),hp⟩

end Holomorphic

end Cue.OuterAsymptotic
