import Cue.ResidueNormalized

/-!
# Continuing the coefficient comparison in k

The accumulation point in the patch of the common convergence strip does not have to
contain the target parameter. Only holomorphy of the six leading
coefficients on the nonresonant half-plane is used for this step.
-/
noncomputable section
namespace Cue.ResidueParameter

open Complex Set Filter Cone Frobenius Connection Mellin ResidueNormalized
open scoped Topology Real

variable {k z : ℂ} {f g : ℂ → ℂ}

def domain := {k : ℂ | -1 < k.re ∧ Nonresonant k}

theorem off_axis (h : k.im ≠ 0) : Nonresonant k := by
  constructor <;> intro n he <;> apply h <;>
    have hi := congrArg Complex.im he <;> norm_num at hi <;> linarith

private theorem half (c : ℝ) (hc : c ^ 2 = 1) :
    IsPreconnected (domain ∩ {w : ℂ | 0 ≤ c*w.im}) := by
  let u := {w : ℂ | -1 < w.re} ∩ {w : ℂ | 0 < c*w.im}
  have h : IsPreconnected u :=
    ((convex_halfSpace_gt reLm.isLinear (-1)).inter
      (convex_halfSpace_gt (c • imLm).isLinear 0)).isPreconnected
  refine h.subset_closure ?_ ?_
  · intro w hw
    have hw' : 0 < c*w.im := hw.2
    exact ⟨⟨hw.1,off_axis (by intro he; simp [he] at hw')⟩,hw'.le⟩
  intro w hw
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨w + ((c * (ε/2) : ℝ):ℂ) * I,⟨?_,?_⟩,?_⟩
  · change -1 < (w + ((c * (ε/2) : ℝ):ℂ) * I).re
    simpa using hw.1.1
  · change 0 < c*(w + ((c * (ε/2) : ℝ):ℂ) * I).im
    have hw' : 0 ≤ c*w.im := hw.2
    simp only [add_im,mul_I_im,ofReal_re]
    rw [mul_add,← mul_assoc,← sq,hc,one_mul]
    linarith
  · have hc' : |c| = 1 := by nlinarith [sq_abs c,abs_nonneg c]
    rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_mul,norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,hc',one_mul,abs_of_pos (by positivity)]
    linarith

theorem connected : IsPreconnected domain := by
  have hm : (1/5:ℂ) ∈ domain := by
    refine ⟨by norm_num,?_⟩
    constructor
    · intro n hn
      have hh : (4:ℂ) = 5*(n:ℂ) := by linear_combination 5*hn
      have : (4:ℤ) = 5*n := by exact_mod_cast hh
      omega
    · intro n hn
      have hh : (3:ℂ) = 5*(n:ℂ) := by linear_combination 5*hn
      have : (3:ℤ) = 5*n := by exact_mod_cast hh
      omega
  have he : domain = (domain ∩ {w : ℂ | 0 ≤ 1*w.im}) ∪ (domain ∩ {w : ℂ | 0 ≤ -1*w.im}) := by
    ext w
    simp only [mem_union,mem_inter_iff,mem_setOf_eq,one_mul,neg_one_mul,neg_nonneg]
    exact ⟨fun h => (le_total 0 w.im).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  rw [he]
  exact IsPreconnected.union (1/5) ⟨hm, by norm_num⟩ ⟨hm,by norm_num⟩
    (half 1 (by norm_num)) (half (-1) (by norm_num))

private theorem gamma_regular {w : ℂ} (h : ∀ n : ℕ, w ≠ -n) :
    AnalyticAt ℂ Gamma w := by
  have ht := (differentiable_one_div_Gamma.analyticAt w).inv
    (inv_ne_zero (Gamma_ne_zero h))
  change AnalyticAt ℂ (Gamma⁻¹)⁻¹ w at ht
  rwa [inv_inv] at ht

private theorem beta_regular (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : ∀ n : ℕ, f k ≠ -n) (hb : ∀ n : ℕ, g k ≠ -n) :
    AnalyticAt ℂ (fun t => beta Gamma (f t) (g t)) k := by
  have hr := (differentiable_one_div_Gamma.analyticAt (f k + g k)).comp
    (f := f + g) (x := k) ((hf.analyticAt k).add (hg.analyticAt k))
  simp only [beta, div_eq_mul_inv]
  exact (((gamma_regular ha).comp (hf.analyticAt k)).mul
    ((gamma_regular hb).comp (hg.analyticAt k))).mul hr

private theorem positive {a : ℂ} (h : 0 < a.re) (n : ℕ) : a ≠ -(n:ℂ) := by
  intro e
  rw [e] at h
  norm_num at h
  exact (Nat.cast_nonneg n).not_gt h

private theorem transverse_at (hk : Nonresonant k) : AnalyticAt ℂ transverse k := by
  refine beta_regular (f := fun _ => 1/2) (g := fun z => -z - 1/2)
    (by fun_prop) (by fun_prop) (positive (by norm_num)) ?_
  intro n he
  apply hk.1 (4*(n:ℤ)-2)
  push_cast
  linear_combination -4*he

private theorem angular_at (hk : Nonresonant k) : AnalyticAt ℂ angularFactor k := by
  have h : Differentiable ℂ (fun z : ℂ => (2:ℂ)^(-z-2)) :=
    fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl (by norm_num))
  refine (h.analyticAt _).mul (beta_regular (f := fun z => -z-5/2) (g := fun _ => 3/2)
    (by fun_prop) (by fun_prop) ?_ (positive (by norm_num)))
  intro n he
  apply hk.1 (4*(n:ℤ)-10)
  push_cast
  linear_combination -4*he

private theorem J_at (hk : Nonresonant k) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (he : f k = w₃ k ∨ f k = w₂ k) (i : Bool) :
    AnalyticAt ℂ (fun z => Models.J i (f z) z) k := by
  have hw (n : ℕ) : f k ≠ -(n:ℂ) := by
    obtain ⟨_,a,c⟩ := avoid_taylor hk (-(n:ℤ))
    rcases he with e|e
    · simpa [e] using a
    · simpa [e] using c
  have hp (n : ℕ) : p k ≠ -(n:ℂ) := by
    intro h
    apply hk.1 (-2*(n:ℤ)-4)
    push_cast
    unfold p at h
    linear_combination 2*h
  have hq (n : ℕ) : 1-f k-p k ≠ -(n:ℂ) := by
    intro h
    obtain ⟨_,a,c⟩ := avoid_radial hk n
    have hn : d (f k) k ≠ ((n:ℤ):ℂ) := by
      rcases he with e|e
      · rw [e]; exact a
      · rw [e]; exact c
    apply hn
    unfold p at h
    unfold d
    push_cast
    linear_combination -h
  have hd : Differentiable ℂ p := by unfold p; fun_prop
  have hu : Differentiable ℂ (fun z => 1-f z-p z) := ((differentiable_const _).sub hf).sub hd
  cases i
  · exact beta_regular hf hu hw hq
  · exact (beta_regular hf hd hw hp).add (beta_regular hu hd hq hp)

theorem radial_analytic (i : Bool) : AnalyticOnNhd ℂ (radialValue i) domain := by
  intro k hk
  have ha : Differentiable ℂ (fun z : ℂ => (4:ℂ) ^ w₃ z) := fun _ =>
    DifferentiableAt.const_cpow (by unfold w₃; fun_prop) (.inl (by norm_num))
  have hb : Differentiable ℂ (fun z : ℂ => (6:ℂ) ^ (2*z+1)) := fun _ =>
    DifferentiableAt.const_cpow (by fun_prop) (.inl (by norm_num))
  have hd : Differentiable ℂ D := by
    have hh : Differentiable ℂ (fun z : ℂ => (2:ℂ) ^ (9+4*z)) := fun _ =>
      DifferentiableAt.const_cpow (by fun_prop) (.inl (by norm_num))
    unfold D
    exact ((hh.mul_const _).mul_const _).div_const _
  have hj := J_at hk.2 w₃ (by unfold w₃; fun_prop) (.inl rfl) i
  exact (((((analyticAt_const.mul (ha.analyticAt k)).mul (hd.analyticAt k)).mul
    (hb.analyticAt k)).mul (transverse_at hk.2)).mul (angular_at hk.2)).mul hj

theorem pair_analytic (i : Bool) : AnalyticOnNhd ℂ (pairValue i) domain := by
  intro k hk
  have ha : Differentiable ℂ (fun z : ℂ => (2:ℂ) ^ (2*z+5)) := fun _ =>
    DifferentiableAt.const_cpow (by fun_prop) (.inl (by norm_num))
  have hp : 0 < (k+5/2).re := by norm_num; linarith [hk.1]
  have hb := beta_regular (k := k) (f := fun z => z+5/2) (g := fun _ => 1/2)
    (by fun_prop) (by fun_prop) (positive hp) (positive (by norm_num))
  have hj := J_at hk.2 w₂ (by unfold w₂; fun_prop) (.inr rfl) i
  exact (((analyticAt_const.mul (transverse_at hk.2)).mul (ha.analyticAt k)).mul hb).mul hj

/-- Holomorphic dependence is needed only for the three scalar
coefficients. No joint continuation of the whole remainder is used. -/
structure Varies (e : ℂ → Expansion) : Prop where
  leading₄ : AnalyticOnNhd ℂ (fun k => (e k).F₄ 0) domain
  leading₃ : AnalyticOnNhd ℂ (fun k => (e k).F₃ 0) domain
  leading₂ : AnalyticOnNhd ℂ (fun k => (e k).F₂ 0) domain

/-- Each k may use its own cutoff and its own finite chart formula. -/
def Patch (left right : ℂ → Expansion) (z : ℂ) :=
  z ∈ domain ∧ ∃ᶠ k in 𝓝[≠] z, k ∈ domain ∧
    ∃ (A : ℂ) (χ ψ : ℝ → ℂ), Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      Nonempty (Data true k A χ ψ (left k)) ∧ Nonempty (Data false k A χ ψ (right k))

variable {left right : ℂ → Expansion}

theorem comparison (hl : Varies left) (hr : Varies right) (h : Patch left right z)
    (hk : k ∈ domain) :
    (left k).F₄ 0 = (right k).F₄ 0 ∧
    (left k).F₃ 0 = radialValue true k ∧ (right k).F₃ 0 = radialValue false k ∧
    (left k).F₂ 0 = pairValue true k ∧ (right k).F₂ 0 = pairValue false k := by
  have hz := h.1
  have he : ∃ᶠ x in 𝓝[≠] z,
      (left x).F₄ 0 = (right x).F₄ 0 ∧
      (left x).F₃ 0 = radialValue true x ∧ (right x).F₃ 0 = radialValue false x ∧
      (left x).F₂ 0 = pairValue true x ∧ (right x).F₂ 0 = pairValue false x := by
    refine h.2.mono ?_
    intro x hx
    obtain ⟨hd,_,_,_,hc,hs,⟨l⟩,⟨r⟩⟩ := hx
    obtain ⟨a₄,a₃,a₂⟩ := values hd.1 hd.2 hc hs l
    obtain ⟨b₄,b₃,b₂⟩ := values hd.1 hd.2 hc hs r
    exact ⟨a₄.trans b₄.symm,a₃,b₃,a₂,b₂⟩
  exact ⟨hl.leading₄.eqOn_of_preconnected_of_frequently_eq hr.leading₄ connected hz
      (he.mono (fun _ h => h.1)) hk,
    hl.leading₃.eqOn_of_preconnected_of_frequently_eq (radial_analytic true) connected hz
      (he.mono (fun _ h => h.2.1)) hk,
    hr.leading₃.eqOn_of_preconnected_of_frequently_eq (radial_analytic false) connected hz
      (he.mono (fun _ h => h.2.2.1)) hk,
    hl.leading₂.eqOn_of_preconnected_of_frequently_eq (pair_analytic true) connected hz
      (he.mono (fun _ h => h.2.2.2.1)) hk,
    hr.leading₂.eqOn_of_preconnected_of_frequently_eq (pair_analytic false) connected hz
      (he.mono (fun _ h => h.2.2.2.2)) hk⟩

/-- Continuation from any accumulating sequence to all nonresonant k with Re k > -1. -/
theorem scaled_ratios (hl : Varies left) (hr : Varies right) (h : Patch left right z)
    (hk : k ∈ domain) :
    (left k).F₄ 0 = (right k).F₄ 0 ∧
    (right k).F₃ 0 ≠ 0 ∧ (right k).F₂ 0 ≠ 0 ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) := by
  obtain ⟨h₄,a,b,c,d⟩ := comparison hl hr h hk
  rw [a,b,c,d]
  exact ⟨h₄,gammaRatios hk.2⟩

theorem first_analytic : AnalyticOnNhd ℂ firstExterior domain := by
  intro k hk
  have h (n : ℕ) (hn : 1 ≤ n) : k+n ≠ 0 := by
    intro he
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hr := congrArg Complex.re he
    simp at hr
    linarith [hk.1]
  have ha : Differentiable ℂ (fun z : ℂ => (9:ℂ)^z) := fun _ =>
    DifferentiableAt.const_cpow differentiableAt_id (.inl (by norm_num))
  have hp : Differentiable ℂ (fun z : ℂ => 2*z+5) := by fun_prop
  have hq : Differentiable ℂ (fun z : ℂ => 4*z+10) := by fun_prop
  have hu : 0 < (2*k+5).re := by norm_num; linarith [hk.1]
  have hG := (gamma_regular (positive hu)).comp (f := fun z : ℂ => 2*z+5) (x := k) (hp.analyticAt k)
  have hI := (differentiable_one_div_Gamma.analyticAt (4*k+10)).comp (f := fun z : ℂ => 4*z+10) (x := k) (hq.analyticAt k)
  have hc : Differentiable ℂ (fun z : ℂ => 2*π*z) := by fun_prop
  have ht : AnalyticAt ℂ (fun z : ℂ => tan (2*π*z)) k := by
    simp_rw [tan_eq_sin_div_cos]
    refine (analyticAt_sin.comp (hc.analyticAt k)).div (analyticAt_cos.comp (hc.analyticAt k)) ?_
    intro hz
    change cos (2*π*k) = 0 at hz
    apply tangent_ne hk.2
    rw [tan_eq_sin_div_cos,hz,div_zero]
  have hr : AnalyticAt ℂ (fun z : ℂ =>
      (2*z+5)*(2*z+7) / ((z+1)^2*(z+2)^2*(z+3)*(z+4))) k := by
    refine AnalyticAt.div (Differentiable.analyticAt (by fun_prop) _)
      (Differentiable.analyticAt (by fun_prop) _) ?_
    simpa only [Nat.cast_ofNat,Nat.cast_one] using mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (h 1 (by norm_num))) (pow_ne_zero 2 (h 2 (by norm_num))))
        (h 3 (by norm_num))) (h 4 (by norm_num))
  have hf : Differentiable ℂ (fun z : ℂ => 81*(Real.sqrt 3:ℂ)*(9:ℂ)^z/(128*(π:ℂ)^2)) :=
    ((differentiable_const _).mul ha).div_const _
  have hb : AnalyticAt ℂ (fun z => Gamma (2*z+5)^2 / Gamma (4*z+10)) k := by
    simp only [div_eq_mul_inv]
    exact (hG.pow 2).mul hI
  exact (((hf.analyticAt k).mul hr).mul hb).mul ht

/-- The first exterior value needs to be established only on one
accumulating set. It may be disjoint from the initial Mellin strip. -/
theorem ratios {y : ℂ} (hl : Varies left) (hr : Varies right) (h : Patch left right z)
    (hy : y ∈ domain) (he : ∃ᶠ w in 𝓝[≠] y, (right w).F₄ 0 = firstExterior w)
    (hk : k ∈ domain) :
    (left k).F₄ 0 / (right k).F₄ 0 = 1 ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) := by
  have h₀ : (right k).F₄ 0 = firstExterior k :=
    hr.leading₄.eqOn_of_preconnected_of_frequently_eq first_analytic connected hy he hk
  obtain ⟨h₄,_,_,h'⟩ := scaled_ratios hl hr h hk
  exact ⟨by rw [h₄,h₀,div_self (firstExterior_ne hk.2)],h'⟩

/-- For (4.5) interpreted meromorphically the exterior formula on a
sample set can be replaced by nontriviality at just one point. This even
allows the first denominator to vanish at the target itself. -/
theorem ratios_germ {y : ℂ} (hl : Varies left) (hr : Varies right)
    (h : Patch left right z) (hy : y ∈ domain) (he : (right y).F₄ 0 ≠ 0)
    (hk : k ∈ domain) :
    (∀ᶠ w in 𝓝[≠] k, (left w).F₄ 0 / (right w).F₄ 0 = 1) ∧
    (left k).F₃ 0 / (right k).F₃ 0 = 2 * cos (π * k) ∧
    (left k).F₂ 0 / (right k).F₂ 0 = -cot (π * k) := by
  have hf : ∃ᶠ x in 𝓝[≠] z, (left x).F₄ 0 = (right x).F₄ 0 :=
    h.2.mono fun _ hx => (comparison hl hr h hx.1).1
  have h₀ : ∀ᶠ x in 𝓝 z, (left x).F₄ 0 - (right x).F₄ 0 = 0 :=
    ((hl.leading₄ z h.1).sub (hr.leading₄ z h.1)).frequently_zero_iff_eventually_zero.mp
      (hf.mono fun _ hh => sub_eq_zero.mpr hh)
  have heq := ResidueWindow.continue_on connected
    (F := fun x => (left x).F₄ 0) (G := fun x => (right x).F₄ 0)
    (fun x hx => (hl.leading₄ x hx).meromorphicAt)
    (fun x hx => (hr.leading₄ x hx).meromorphicAt) h.1
    (h₀.mono fun _ hh => sub_eq_zero.mp hh) hk
  have hne : ∀ᶠ w in 𝓝[≠] k, (right w).F₄ 0 ≠ 0 := by
    refine (hr.leading₄ k hk).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hh
    have hzero : (fun x => (right x).F₄ 0) =ᶠ[𝓝 k] (fun _ => 0) :=
      (hr.leading₄ k hk).frequently_zero_iff_eventually_zero.mp hh.frequently
    exact he (hr.leading₄.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) connected hk hzero hy)
  refine ⟨?_,(scaled_ratios hl hr h hk).2.2.2⟩
  filter_upwards [heq,hne] with w ha hb
  exact (congrArg (fun x => x / (right w).F₄ 0) ha).trans (div_self hb)

end Cue.ResidueParameter
