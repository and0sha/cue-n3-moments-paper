import Cue.MixedTaylor

/-!
# Integration of the Taylor faces in the outer chart

This file keeps the two endpoint cutoffs explicit. In particular the
singular terms in the overlap are computed before either cutoff tends
to zero.
-/
noncomputable section
namespace Cue.OuterFaces

open MixedTaylor Set Complex MeasureTheory
open scoped ContDiff

variable {C q δ : ℝ}

def J (a b : ℝ) (d : ℂ) (f : ℝ → ℂ) :=
  ∫ r : ℝ in a..b, (r:ℂ)^(d-1) * f r

private theorem pos (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) :
    ∀ r ∈ uIcc (C*q) δ, 0 < r := by
  rw [uIcc_of_le hδ]
  exact fun _ hr => (mul_pos hC hq).trans_le hr.1

private theorem subst_power {r : ℝ} (hq : 0 < q) (hr : 0 < r) (d : ℂ) :
    (r:ℂ)^(d-1) = (q:ℂ)^d * ((q:ℂ) / r^2 * ((q/r : ℝ):ℂ)^(-d-1)) := by
  have hs := div_pos hq hr
  have hm := mul_cpow_ofReal_nonneg hs.le hr.le d
  rw [← ofReal_mul, div_mul_cancel₀ _ hr.ne'] at hm
  have ht := ofReal_ne_zero.mpr hs.ne'
  have hr' := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_sub _ _ hr', cpow_sub _ _ ht, cpow_neg, cpow_one, cpow_one, hm]
  have hn := cpow_ne_zero_iff.mpr (.inl ht : ((q/r : ℝ):ℂ) ≠ 0 ∨ d = 0)
  have hs' : (q:ℂ) = ((q/r : ℝ):ℂ) * r := by
    rw [← ofReal_mul, div_mul_cancel₀ _ hr.ne']
  conv_rhs => arg 2; arg 1; arg 1; rw [hs']
  field_simp

theorem reciprocal (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    J (C*q) δ d (fun r => f (q/r)) = (q:ℂ)^d * J (q/δ) (1/C) (-d) f := by
  have hp := pos hC hq hδ
  let g := fun r : ℝ => (r:ℂ)^(-d-1) * f r
  have h' : ∀ r ∈ uIcc (C*q) δ, HasDerivAt (fun r : ℝ => q/r) (-(q/r^2)) r := by
    intro r hr
    convert (hasDerivAt_const r q).div (hasDerivAt_id' r) (hp r hr).ne' using 1
    ring
  have hc : ContinuousOn (fun r => -(q/r^2)) (uIcc (C*q) δ) := by
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero _ (hp r hr).ne')).neg
  have hg : ContinuousOn g ((fun r => q/r) '' uIcc (C*q) δ) := by
    apply ContinuousOn.mul _ hf.continuousOn
    apply continuousOn_of_forall_continuousAt
    rintro _ ⟨r,hr,rfl⟩
    exact continuousAt_ofReal_cpow_const _ _ (.inr (div_pos hq (hp r hr)).ne')
  have h := intervalIntegral.integral_comp_smul_deriv' h' hc hg
  rw [show q/(C*q) = 1/C by field_simp, intervalIntegral.integral_symm (q/δ) (1/C)] at h
  unfold J
  change _ = (q:ℂ)^d * ∫ x in q/δ..1/C, g x
  rw [← neg_eq_iff_eq_neg.mpr h, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  -- use the reflected equality so that the change of orientation cancels the sign
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [g,Function.comp_apply,Complex.real_smul,ofReal_neg,ofReal_div,ofReal_pow]
  rw [subst_power hq (hp r hr) d, ofReal_div]
  ring

theorem regular_power (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ) (j : ℕ)
    (f : ℝ → ℂ) :
    J (C*q) δ d (fun r => coeff j (q/r) * f r) =
      coeff j q * J (C*q) δ (d-j) f := by
  unfold J coeff
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  have hr' := ofReal_ne_zero.mpr (pos hC hq hδ r hr).ne'
  rw [show d - j - 1 = d - 1 - j by ring, cpow_sub _ j hr', cpow_natCast, ofReal_div, div_pow]
  ring

theorem scaled_power (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ) (i : ℕ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    J (C*q) δ d (fun r => coeff i r * f (q/r)) =
      (q:ℂ)^(d+i) / i.factorial * J (q/δ) (1/C) (-(d+i)) f := by
  rw [div_mul_eq_mul_div, ← reciprocal hC hq hδ _ hf]
  unfold J coeff
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  have hr' := ofReal_ne_zero.mpr (pos hC hq hδ r hr).ne'
  rw [show d + i - 1 = d - 1 + i by ring, cpow_add _ _ hr', cpow_natCast]
  ring

section Split

variable {a b : ℝ} {d : ℂ}
private theorem integ (hp : ∀ r ∈ uIcc a b, 0 < r)
    {f : ℝ → ℂ} (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable (fun r : ℝ => (r:ℂ)^(d-1) * f r) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.mul (continuousOn_of_forall_continuousAt ?_) hf
  intro r hr
  exact continuousAt_ofReal_cpow_const r (d-1) (.inr (hp r hr).ne')

private theorem split (hp : ∀ r ∈ uIcc a b, 0 < r)
    {f g h l : ℝ → ℂ} (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (hh : ContinuousOn h (uIcc a b)) (hl : ContinuousOn l (uIcc a b)) :
    J a b d (fun r => f r + g r - h r + l r) =
      J a b d f + J a b d g - J a b d h + J a b d l := by
  unfold J
  simp only [mul_add,mul_sub]
  rw [intervalIntegral.integral_add (((integ hp hf).add (integ hp hg)).sub (integ hp hh))
    (integ hp hl), intervalIntegral.integral_sub ((integ hp hf).add (integ hp hg))
      (integ hp hh), intervalIntegral.integral_add (integ hp hf) (integ hp hg)]

private theorem sum (hp : ∀ r ∈ uIcc a b, 0 < r)
    (n : ℕ) {f : ℕ → ℝ → ℂ} (hf : ∀ i, ContinuousOn (f i) (uIcc a b)) :
    J a b d (fun r => ∑ i ∈ Finset.range n, f i r) =
      ∑ i ∈ Finset.range n, J a b d (f i) := by
  unfold J
  simp only [Finset.mul_sum]
  exact intervalIntegral.integral_finset_sum fun i _ => integ hp (hf i)

end Split

def cross (C δ q : ℝ) (d : ℂ) (i j : ℕ) (a : ℂ) :=
  (((δ:ℂ)^(d+i-j) * (q:ℂ)^j - (C:ℂ)^(d+i-j) * (q:ℂ)^(d+i)) / (d+i-j)) *
    (a / ((i.factorial:ℂ)*j.factorial))

theorem cross_eq (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ)
    (i j : ℕ) (a : ℂ) (hd : d + i - j ≠ 0) :
    J (C*q) δ d (fun r => coeff i r * coeff j (q/r) * a) = cross C δ q d i j a := by
  unfold cross J coeff
  rw [← Outer.monomial hC hq hδ d i j hd, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [ofReal_div]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℂ}

private theorem coeff_cont {s : Set ℝ} {r : ℝ → ℝ} (i : ℕ) (hr : ContinuousOn r s) :
    ContinuousOn (fun x => coeff i (r x)) s :=
  ((continuous_ofReal.comp_continuousOn hr).pow _).div_const _

theorem faces (hf : ContDiff ℝ ∞ F) (u v p : E) (m n : ℕ)
    (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ)
    (hd : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n, d + (i:ℂ) - j ≠ 0) :
    J (C*q) δ d (fun r => F (p + r • u + (q/r) • v)) =
      (∑ i ∈ Finset.range m, (q:ℂ)^(d+i) / i.factorial *
        J (q/δ) (1/C) (-(d+i)) (fun x => (D u)^[i] F (p + x • v))) +
      (∑ j ∈ Finset.range n, coeff j q *
        J (C*q) δ (d-j) (fun x => (D v)^[j] F (p + x • u))) -
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        cross C δ q d i j ((D v)^[j] ((D u)^[i] F) p)) +
      J (C*q) δ d (fun r => mixed u v m n r (q/r) F p) := by
  have hp := pos hC hq hδ
  let s := uIcc (C*q) δ
  have hq' : ContinuousOn (fun r => q/r) s :=
    continuousOn_const.div continuousOn_id (fun r hr => (hp r hr).ne')
  have hcv (i : ℕ) : Continuous (fun x : ℝ => (D u)^[i] F (p + x • v)) :=
    (smooth_iter hf u i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hu (i : ℕ) : ContinuousOn (fun r => coeff i r * (D u)^[i] F (p + (q/r) • v)) s :=
    (coeff_cont i continuousOn_id).mul ((hcv i).comp_continuousOn hq')
  have hv (j : ℕ) : ContinuousOn (fun r => coeff j (q/r) * (D v)^[j] F (p + r • u)) s :=
    (coeff_cont j hq').mul (((smooth_iter hf v j).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
  have hc (i j : ℕ) : ContinuousOn (fun r => coeff i r * coeff j (q/r) *
      (D v)^[j] ((D u)^[i] F) p) s :=
    ((coeff_cont i continuousOn_id).mul (coeff_cont j hq')).mul continuousOn_const
  have hm : ContinuousOn (fun r => mixed u v m n r (q/r) F p) s := by
    have hg : Continuous (fun y : ℝ × ℝ => mixed u v m n y.1 y.2 F p) :=
      continuous_mixed hf u v m n continuous_const continuous_fst continuous_snd
    have h := hg.comp_continuousOn (continuousOn_id.prodMk hq')
    exact h
  have hm' (i : ℕ) := continuousOn_finset_sum (Finset.range n) (fun j _ => hc i j)
  simp_rw [expansion hf u v p m n]
  unfold T overlap
  rw [split hp (continuousOn_finset_sum _ (fun i _ => hu i))
    (continuousOn_finset_sum _ (fun j _ => hv j))
    (continuousOn_finset_sum _ (fun i _ => hm' i)) hm, sum hp m hu, sum hp n hv, sum hp m hm']
  congr 1
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun i _ => scaled_power hC hq hδ d i (hcv i)
  · exact Finset.sum_congr rfl fun j _ => regular_power hC hq hδ d j _
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum hp n (hc i)]
    exact Finset.sum_congr rfl fun j hj => cross_eq hC hq hδ d i j _ (hd i hi j hj)


/-- A uniform compact-set bound for the endpoint tail omitted by a finite cutoff.
It applies to z = d−j and z = −d−i, using M above the two thresholds. -/
theorem tail (hf : ContDiff ℝ ∞ F) (v : E) (M : ℕ) {K : Set E} (hK : IsCompact K)
    (b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ r ∈ Icc 0 b, ∀ z : ℂ, 0 < z.re + M →
      IntervalIntegrable (fun x : ℝ => (x:ℂ)^(z-1) * R v M x F p) volume 0 r ∧
      ‖J 0 r z (fun x => R v M x F p)‖ ≤ B * r^(z.re + M) / (z.re + M) := by
  have hg : Continuous (fun y : E × ℝ => y.1 + y.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := b))).exists_bound_of_continuousOn
    (((smooth_iter hf v M).continuous.comp hg).continuousOn)
  let A := max B 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨A,hA,?_⟩
  intro p hp r hr z hz
  have hbs : -1 < z.re + M - 1 := by linarith
  have hbi : IntervalIntegrable (fun x : ℝ => A * x^(z.re + M - 1)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' hbs).const_mul _
  have hb (x : ℝ) (hx : x ∈ Ioc 0 r) :
      ‖(x:ℂ)^(z-1) * R v M x F p‖ ≤ A * x^(z.re + M - 1) := by
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,sub_re,one_re]
    apply (mul_le_mul_of_nonneg_left (R_bound hf v p M hx.1.le hA ?_)
      (Real.rpow_nonneg hx.1.le _)).trans_eq
    · rw [show z.re + M - 1 = z.re - 1 + M by ring, Real.rpow_add hx.1,Real.rpow_natCast]
      ring
    · intro y hy
      exact (hB (p,y) ⟨hp,hy.1,hy.2.trans (hx.2.trans hr.2)⟩).trans (le_max_left _ _)
  have hR : Continuous (fun x => R v M x F p) := by
    apply Continuous.sub (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    unfold T coeff
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_ofReal.pow _).div_const _).mul continuous_const
  constructor
  · apply hbi.mono_fun'
    · exact (show Measurable (fun x : ℝ => (x:ℂ)^(z-1)) by fun_prop).mul hR.measurable
        |>.aestronglyMeasurable
    · rw [uIoc_of_le hr.1]
      exact (ae_restrict_mem measurableSet_Ioc).mono hb
  · unfold J
    refine (intervalIntegral.norm_integral_le_of_norm_le hr.1
      (Filter.Eventually.of_forall hb) hbi).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (.inl hbs),sub_add_cancel,
      Real.zero_rpow hz.ne',sub_zero,mul_div_assoc]


/-- Subtracted one-dimensional endpoint integral. Putting a = 0 evaluates
the continued coefficient when Re z + m > 0, with the poles excluded. -/
def endpoint (v : E) (m : ℕ) (a b : ℝ) (z : ℂ) (F : E → ℂ) (p : E) :=
  J a b z (fun x => R v m x F p) +
    ∑ i ∈ Finset.range m, (b:ℂ)^(z+i) * (D v)^[i] F p / (i.factorial * (z+i))

theorem endpoint_tail (hf : ContDiff ℝ ∞ F) (v : E) (m : ℕ) {K : Set E} (hK : IsCompact K)
    (b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ a ∈ Ioc 0 b, ∀ z : ℂ, 0 < z.re + m →
      ‖endpoint v m 0 b z F p - endpoint v m a b z F p‖ ≤
        B * a^(z.re + m) / (z.re + m) := by
  obtain ⟨B,hB,h⟩ := tail hf v m hK b
  refine ⟨B,hB,?_⟩
  intro p hp a ha z hz
  obtain ⟨hi,hb⟩ := h p hp a ⟨ha.1.le,ha.2⟩ z hz
  have hR : Continuous (fun x => R v m x F p) := by
    apply Continuous.sub (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    unfold T coeff
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_ofReal.pow _).div_const _).mul continuous_const
  have hp' : ∀ r ∈ uIcc a b, 0 < r := by
    rw [uIcc_of_le ha.2]
    exact fun _ hr => ha.1.trans_le hr.1
  unfold endpoint J
  rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
    hi (integ hp' hR.continuousOn), add_sub_cancel_right]
  exact hb

theorem endpoint_eq (hf : ContDiff ℝ ∞ F) (v p : E) (m : ℕ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (z : ℂ) (hz : ∀ i ∈ Finset.range m, z + (i:ℂ) ≠ 0) :
    endpoint v m a b z F p =
      J a b z (fun x => F (p+x • v)) +
        ∑ i ∈ Finset.range m, (a:ℂ)^(z+i) * (D v)^[i] F p / (i.factorial * (z+i)) := by
  have hp : ∀ r ∈ uIcc a b, 0 < r := by
    rw [uIcc_of_le hab]
    exact fun _ hr => ha.trans_le hr.1
  have hc (i : ℕ) : ContinuousOn (fun x => coeff i x * (D v)^[i] F p) (uIcc a b) :=
    (coeff_cont i continuousOn_id).mul continuousOn_const
  have he : J a b z (fun x => R v m x F p) =
      J a b z (fun x => F (p + x • v)) - J a b z (fun x => T v m x F p) := by
    have hf' : Continuous (fun x : ℝ => F (p + x • v)) :=
      hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    unfold R J
    simp only [mul_sub]
    exact intervalIntegral.integral_sub (integ hp hf'.continuousOn)
      (integ hp (continuousOn_finset_sum _ (fun i _ => hc i)))
  rw [endpoint,he]
  unfold T
  rw [sum hp m hc, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : z+i-1 ≠ -1 := fun h => hz i hi (by linear_combination h)
  have hx : (0:ℝ) ∉ uIcc a b := fun h => (lt_irrefl _ (hp _ h))
  have hm : J a b z (fun x => coeff i x * (D v)^[i] F p) =
      (∫ x : ℝ in a..b, (x:ℂ)^(z+i-1)) * ((D v)^[i] F p / i.factorial) := by
    unfold J coeff
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x h
    dsimp only
    rw [show z+i-1 = z-1+i by ring, cpow_add _ _ (ofReal_ne_zero.mpr (hp _ h).ne'),
      cpow_natCast]
    ring
  rw [hm, integral_cpow (.inr ⟨hi',hx⟩),sub_add_cancel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem scaled_correction (hδ : 0 < δ) (hq : 0 < q) (d : ℂ) (i j : ℕ) :
    (q:ℂ)^(d+i) * ((q/δ:ℝ):ℂ)^(-(d+i)+j) = (δ:ℂ)^(d+i-j) * (q:ℂ)^j := by
  let z := d+i-j
  have h := mul_cpow_ofReal_nonneg (div_pos hq hδ).le hδ.le z
  rw [← ofReal_mul, div_mul_cancel₀ _ hδ.ne'] at h
  have ht : ((q/δ:ℝ):ℂ)^z ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (div_pos hq hδ).ne'))
  rw [show -(d+i)+j = -z by unfold z; ring, cpow_neg,
    show d+i = z+j by unfold z; ring, cpow_add _ _ (ofReal_ne_zero.mpr hq.ne'),cpow_natCast,h]
  rw [add_sub_cancel_right]
  field_simp

private theorem regular_correction (hC : 0 < C) (hq : 0 < q) (d : ℂ) (i j : ℕ) :
    (q:ℂ)^j * ((C*q:ℝ):ℂ)^(d-j+i) = (C:ℂ)^(d+i-j) * (q:ℂ)^(d+i) := by
  rw [ofReal_mul,mul_cpow_ofReal_nonneg hC.le hq.le, show d-j+i=d+i-j by ring,
    cpow_sub (d+i) j (ofReal_ne_zero.mpr hq.ne'),cpow_natCast]
  have hj := pow_ne_zero j (ofReal_ne_zero.mpr hq.ne')
  field_simp


private theorem iter_interchange (hf : ContDiff ℝ ∞ F) (u v : E) (m n : ℕ) :
    (D u)^[m] ((D v)^[n] F) = (D v)^[n] ((D u)^[m] F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, commute_iter (smooth_iter hf _ _),
      Function.iterate_succ_apply']

private theorem corrections (hf : ContDiff ℝ ∞ F) (u v p : E)
    (hC : 0 < C) (hq : 0 < q) (hδ : 0 < δ) (d : ℂ) (i j : ℕ) :
    (q:ℂ)^(d+i) / i.factorial *
      (((q/δ:ℝ):ℂ)^(-(d+i)+j) * (D v)^[j] ((D u)^[i] F) p / (j.factorial * (-(d+i)+j))) +
    coeff j q * (((C*q:ℝ):ℂ)^(d-j+i) * (D u)^[i] ((D v)^[j] F) p / (i.factorial * (d-j+i))) =
      -cross C δ q d i j ((D v)^[j] ((D u)^[i] F) p) := by
  rw [coeff, cross]
  rw [show (D u)^[i] ((D v)^[j] F) = (D v)^[j] ((D u)^[i] F) from iter_interchange hf u v i j]
  have h₁ := scaled_correction hδ hq d i j
  have h₂ := regular_correction hC hq d i j
  rw [← h₁, ← h₂,show -(d+i)+j = -(d+i-j) by ring, show d-j+i = d+i-j by ring,
    mul_neg,div_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two endpoint families with their moving lower cutoffs.
The overlap vanishes exactly. The omitted tails can be estimated by
endpoint_tail whenever Re d+m−j and −Re d+n−i are positive. The
double remainder satisfies MixedTaylor.integrated_bound when m=n. -/
theorem decomposition (hf : ContDiff ℝ ∞ F) (u v p : E) (m n : ℕ)
    (hC : 0 < C) (hq : 0 < q) (hδ : C*q ≤ δ) (d : ℂ)
    (hd : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n, d + (i:ℂ) - j ≠ 0) :
    J (C*q) δ d (fun r => F (p + r • u + (q/r) • v)) =
      (∑ i ∈ Finset.range m, (q:ℂ)^(d+i) / i.factorial *
        endpoint v n (q/δ) (1/C) (-(d+i)) ((D u)^[i] F) p) +
      (∑ j ∈ Finset.range n, coeff j q *
        endpoint u m (C*q) δ (d-j) ((D v)^[j] F) p) +
      J (C*q) δ d (fun r => mixed u v m n r (q/r) F p) := by
  have hδ' := (mul_pos hC hq).trans_le hδ
  have hl : q/δ ≤ 1/C := by
    rw [div_le_div_iff₀ hδ' hC, one_mul,mul_comm]
    exact hδ
  have h₁ (i : ℕ) (hi : i ∈ Finset.range m) := endpoint_eq (smooth_iter hf u i) v p n
    (div_pos hq hδ') hl (-(d+i)) (fun j hj h => hd i hi j hj (by linear_combination -h))
  have h₂ (j : ℕ) (hj : j ∈ Finset.range n) := endpoint_eq (smooth_iter hf v j) u p m
    (mul_pos hC hq) hδ (d-j) (fun i hi h => hd i hi j hj (by linear_combination h))
  rw [faces hf u v p m n hC hq hδ d hd]
  congr 1
  have e₁ := Finset.sum_congr (rfl : Finset.range m = Finset.range m) fun i hi =>
    congrArg (fun x : ℂ => (q:ℂ)^(d+i) / i.factorial * x) (h₁ i hi)
  have e₂ := Finset.sum_congr (rfl : Finset.range n = Finset.range n) fun j hj =>
    congrArg (fun x : ℂ => coeff j q * x) (h₂ j hj)
  dsimp only at e₁ e₂
  rw [e₁,e₂]
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm (s := Finset.range n), ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [mul_add] using (corrections hf u v p hC hq hδ' d i j).symm

/-- Unequal projection orders keep *every* omitted endpoint integrable.
A quarter-disk in d suffices even when the real part is an integer. -/
theorem orders (d₀ : ℂ) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧ ∀ d ∈ Metric.ball d₀ (1/4),
      (∀ j ∈ Finset.range n, 1/4 ≤ (d-(j:ℂ)).re + m ∧ (d-(j:ℂ)).re + m ≤ (n:ℝ)+1) ∧
      (∀ i ∈ Finset.range m, 1/4 ≤ (-(d+(i:ℂ))).re + n ∧ (-(d+(i:ℂ))).re + n ≤ (m:ℝ)+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N:ℝ) (N-d₀.re + 1))
  obtain ⟨hm₀,hm₁⟩ := max_lt_iff.mp hm
  let n := ⌊d₀.re + (m:ℝ) + 1/2⌋₊
  have hn₀ : (n:ℝ) ≤ d₀.re + m + 1/2 := Nat.floor_le (by linarith)
  have hn₁ : d₀.re + m + 1/2 < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : (N:ℝ) ≤ n := by linarith
  refine ⟨m,n,by exact_mod_cast hm₀.le,by exact_mod_cast hN,?_⟩
  intro d hd
  have hh := (Complex.abs_re_le_norm (d-d₀)).trans_lt (show ‖d-d₀‖ < 1/4 by
    rwa [← dist_eq_norm, ← Metric.mem_ball])
  rw [sub_re,abs_lt] at hh
  constructor
  · intro j hj
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [sub_re,natCast_re]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  · intro i hi
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [neg_re,add_re,natCast_re]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem tail_power {B L U s q t : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hq : 0 < q) (hs : 1/4 ≤ s) (hU : s ≤ U) :
    q^t * (B * (L*q)^s / s) ≤ 4 * B * L^U * q^(t+s) := by
  have hp : 0 < s := by linarith
  rw [Real.mul_rpow (zero_le_one.trans hL) hq.le, Real.rpow_add hq, ← mul_div_assoc]
  calc
    _ ≤ q^t * (B * (L^U * q^s)) / s := by
      gcongr
      exact hL
    _ ≤ q^t * (B * (L^U * q^s)) / (1/4) := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    _ = _ := by ring

/-- Uniform omitted lower tail on the regular face after restoring q^j.
The fixed divisor j! can be applied on both sides. -/
theorem regular_tail (hf : ContDiff ℝ ∞ F) (u : E) (m n j : ℕ)
    {K : Set E} (hK : IsCompact K) (hC : 1 ≤ C) (δ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ q : ℝ, 0 < q → C*q ≤ δ → ∀ d : ℂ,
      1/4 ≤ (d-(j:ℂ)).re + m → (d-(j:ℂ)).re + m ≤ (n:ℝ)+1 →
      ‖(q:ℂ)^j * (endpoint u m 0 δ (d-j) F p - endpoint u m (C*q) δ (d-j) F p)‖ ≤
        B * q^(d.re + m) := by
  obtain ⟨B,hB,h⟩ := endpoint_tail hf u m hK δ
  have hCp := zero_lt_one.trans_le hC
  refine ⟨4 * B * C^((n:ℝ)+1), by positivity, ?_⟩
  intro p hp q hq hδ d hl hu
  rw [norm_mul,norm_pow, Complex.norm_of_nonneg hq.le,← Real.rpow_natCast]
  have hb := h p hp (C*q) ⟨mul_pos hCp hq,hδ⟩ (d-j) (by linarith)
  refine ((mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hq.le (j:ℝ))).trans
    (tail_power hB hC hq hl hu)).trans_eq ?_
  rw [sub_re,natCast_re,show (j:ℝ) + (d.re - j + m) = d.re + m by ring]

/-- Uniform omitted lower tail on the scaled face after restoring q^(d+i). -/
theorem scaled_tail (hf : ContDiff ℝ ∞ F) (v : E) (m n i : ℕ)
    {K : Set E} (hK : IsCompact K) (hδ : δ ≤ 1) (hδ' : 0 < δ) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ q : ℝ, 0 < q → q/δ ≤ 1/C → ∀ d : ℂ,
      1/4 ≤ (-(d+(i:ℂ))).re + n → (-(d+(i:ℂ))).re + n ≤ (m:ℝ)+1 →
      ‖(q:ℂ)^(d+i) * (endpoint v n 0 (1/C) (-(d+i)) F p -
        endpoint v n (q/δ) (1/C) (-(d+i)) F p)‖ ≤ B * q^n := by
  obtain ⟨B,hB,h⟩ := endpoint_tail hf v n hK (1/C)
  have hL : 1 ≤ 1/δ := (le_div_iff₀ hδ').mpr (by simpa)
  refine ⟨4 * B * (1/δ)^((m:ℝ)+1), by positivity, ?_⟩
  intro p hp q hq hq' d hl hu
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hq]
  have hb := h p hp (q/δ) ⟨div_pos hq hδ',hq'⟩ (-(d+i)) (by linarith)
  rw [show q/δ=1/δ*q by ring] at hb ⊢
  refine ((mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hq.le (d+i:ℂ).re)).trans
    (tail_power hB hL hq hl hu)).trans_eq ?_
  rw [neg_re, add_neg_cancel_left, Real.rpow_natCast]

end Cue.OuterFaces
