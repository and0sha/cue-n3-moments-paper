import Cue.SharpData

/-! # Removing the entire radius denominator in the lowering identity -/
noncomputable section
namespace Cue.SharpShift
open SharpData WeakShift Lowering DualPoly ZeroLocus Torus Filter
open scoped Topology ContDiff

variable {k : ℂ}

theorem seven (hk : 4 < k.re) : ContDiff ℝ (7:ℕ) (raw k) := by
  apply contDiff_integral (n := 7) cube_compact (F := weight k)
  have h : ContDiff ℝ (7:ℕ) (kernel k 0 0) := kernel_contDiff (by norm_num; linarith)
  have he : weight k = fun x => Δ x ^ 2 * (e₃ x ^ 2)⁻¹ * kernel k 0 0 (A x) := by
    funext x
    simp [weight,kernel,div_eq_mul_inv]
  rw [he]
  exact ((smooth_Δ.pow 2).mul ((smooth_e₃.pow 2).inv (fun x => pow_ne_zero 2 (e₃_ne x)))).mul
    (h.comp smooth_A)

private theorem polynomial (k : ℂ) (Q : Ring6) :
    Differentiable ℂ (fun z => Period.atPoint (Gauge.coordinates k z) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact differentiable_const _
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X f i hf =>
    have hx (z : ℂ) : Period.atPoint (Gauge.coordinates k z) (MvPolynomial.X i) =
        Gauge.coordinates k z i := MvPolynomial.eval₂_X _ _ _
    simp only [map_mul,hx]
    have hX : Differentiable ℂ (fun z : ℂ => Gauge.coordinates k z i) := by
      by_cases hi : i = 5
      · subst i
        simp only [Gauge.coordinates,Function.update_self]
        exact differentiable_id
      simp only [Gauge.coordinates,Function.update_of_ne hi]
      exact differentiable_const _
    exact hf.mul hX

private theorem thin {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hn : f 0 ≠ 0) (t : ℝ) :
    ∀ᶠ x : ℝ in 𝓝[≠] t, f (Complex.exp x) ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (Complex.exp t), f z ≠ 0 := by
    rcases (hd.analyticAt (Complex.exp t)).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hd.analyticAt z
      have hh : f = fun _ => 0 := ha.eq_of_eventuallyEq analyticOnNhd_const h
      exact (hn (congrFun hh 0)).elim
    · exact h
  have hc : Continuous (fun x : ℝ => Complex.exp x) :=
    Complex.continuous_exp.comp Complex.continuous_ofReal
  have ht : Tendsto (fun x : ℝ => Complex.exp x) (𝓝[≠] t) (𝓝[≠] (Complex.exp t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hc.tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    intro he
    apply hx
    exact Real.exp_injective (Complex.ofReal_injective (by simpa only [Complex.ofReal_exp] using
      (show Complex.exp (x:ℂ) = Complex.exp (t:ℂ) from he)))
  exact ht.eventually h

theorem dense (hk : 4 < k.re) (t : ℝ) :
    ∀ᶠ x in 𝓝[≠] t, coeff k d x ≠ 0 := by
  apply thin (polynomial k d.denote)
  rw [at_zero]
  have h₁ : k+2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this; linarith
  have h₂ : 8*k+13 ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [Complex.mul_re] at this; linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂

def act (R : ℕ → Poly) (k : ℂ) (t : ℝ) :=
  ∑ i ∈ Finset.range 8, coeff k (R i) t * iteratedDeriv i (raw k) t

theorem main (hk : 4 < k.re) (t : ℝ) : act p k t = 0 := by
  rw [act,Finset.sum_range_succ]
  have hz : coeff k (p 7) t = 0 := by simp [p,coeff,Period.nat_0]
  rw [hz,zero_mul,add_zero]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Equation.ode k (by linarith) t)
  intro i hi
  rw [p,if_pos (Finset.mem_range.mp hi)]
  rfl

def delta (i : ℕ) := theta (p i) + prev i

theorem derived (hk : 4 < k.re) (t : ℝ) : act delta k t = 0 := by
  have hf := seven hk
  have hd (i : ℕ) (hi : i ∈ Finset.range 7) :
      HasDerivAt (fun x => coeff k (p i) x * iteratedDeriv i (raw k) x)
        (coeff k (theta (p i)) t * iteratedDeriv i (raw k) t +
        coeff k (p i) t * iteratedDeriv (i+1) (raw k) t) t := by
    rw [← coeff_theta,iteratedDeriv_succ]
    exact (((smooth k _).differentiable (by simp)) t).hasDerivAt.mul
      (((contDiff_nat_iff_iteratedDeriv.mp hf).2 i (Finset.mem_range.mp hi)) t).hasDerivAt
  have he : (fun x => ∑ i ∈ Finset.range 7, coeff k (p i) x * iteratedDeriv i (raw k) x) =
      fun _ => (0:ℂ) := by
    funext x
    have hm := main hk x
    rw [act, Finset.sum_range_succ] at hm
    simpa only [show coeff k (p 7) x = 0 by simp [p,coeff,Period.nat_0],zero_mul,add_zero] using hm
  have hj := (HasDerivAt.fun_sum hd).deriv
  rw [he,deriv_const,Finset.sum_add_distrib] at hj
  simp only [act,delta,coeff_add,add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (fun i => coeff k (prev i) t *
    iteratedDeriv i (raw k) t)]
  have hz : coeff k (theta (p 7)) t = 0 := by
    rw [← coeff_theta, show coeff k (p 7) = fun _ => 0 by funext x; simp [p,coeff,Period.nat_0]]
    exact deriv_const _ _
  simp only [hz,prev,show coeff k 0 t = 0 by simp [coeff,Period.nat_0],zero_mul,add_zero]
  exact hj.symm

theorem eliminate (hk : 4 < k.re) (t : ℝ) :
    factor k * act q k t = coeff k d t * act H k t := by
  have he (i : ℕ) (hi : i ∈ Finset.range 8) :
      factor k * (coeff k (q i) t * iteratedDeriv i (raw k) t) =
      coeff k F t * (coeff k (p i) t * iteratedDeriv i (raw k) t) +
      coeff k G t * (coeff k (delta i) t * iteratedDeriv i (raw k) t) +
      coeff k d t * (coeff k (H i) t * iteratedDeriv i (raw k) t) := by
    have h : coeff k (b * q i) t =
        coeff k (F * p i + G * delta i + d * H i) t :=
      congrArg (fun x => Period.atPoint (Gauge.coordinates k (Complex.exp t)) x)
        (SharpData.identity i hi)
    simp only [coeff_add,coeff_mul,factor_eq] at h
    rw [← mul_assoc,h,add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  have hh : factor k * act q k t = coeff k F t * act p k t +
      coeff k G t * act delta k t + coeff k d t * act H k t := by
    simp only [act,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl he
  simpa only [main hk, derived hk,mul_zero,zero_add] using hh

theorem lower (hk : 4 < k.re) (t : ℝ) :
    (9:ℂ) * coeff k Input.dn[0]! t * raw (k-1) t = act q k t := by
  have hm : DownField.dm k ≠ 0 := by
    unfold DownField.dm
    repeat' apply mul_ne_zero
    all_goals
      intro h
      have hh := congrArg Complex.re h
      norm_num [Complex.mul_re] at hh
      linarith
  have hs := Lowering.shift (k := k) (by simp; linarith) t
  have hq : act q k t = ∑ i ∈ Finset.range 6, coeff k Input.dn.tail[i]! t *
      iteratedDeriv i (raw k) t := by
    rw [act,Finset.sum_range_succ,Finset.sum_range_succ]
    have hz (i : ℕ) (hi : 6 ≤ i) : coeff k (q i) t = 0 := by
      simp [q,not_lt.mpr hi,coeff,Period.nat_0]
    rw [hz 7 (by decide),hz 6 (by decide),zero_mul,zero_mul,add_zero,add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [q,if_pos (Finset.mem_range.mp hi)]
  rw [hq]
  apply mul_left_cancel₀ hm
  rw [← mul_assoc,← mul_assoc,mul_comm (DownField.dm k) 9]
  exact hs

def beta (k : ℂ) := 9 * ShiftIdentity.constant k * factor k

theorem sharp (hk : 4 < k.re) (t : ℝ) :
    beta k * Complex.exp t ^ 2 * raw (k-1) t = act H k t := by
  have hc : Continuous (act H k) := by
    unfold act
    exact continuous_finset_sum _ fun i hi =>
      (smooth _ _).continuous.mul ((contDiff_nat_iff_iteratedDeriv.mp (seven hk)).1 i
        (by have := Finset.mem_range.mp hi; omega))
  have hd : Continuous (fun x : ℝ => beta k * Complex.exp x ^ 2 * raw (k-1) x) :=
    (continuous_const.mul ((Complex.continuous_exp.comp Complex.continuous_ofReal).pow 2)).mul
      (weight_integral_contDiff (by simp;linarith : 3 < (k-1).re)).continuous
  apply tendsto_nhds_unique ((hd.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  apply ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [dense hk t] with x hx
  have he := eliminate hk x
  rw [← lower hk x, SharpData.den_eq] at he
  apply mul_left_cancel₀ hx
  unfold beta
  simpa only [mul_assoc, mul_comm, mul_left_comm] using he.symm

end Cue.SharpShift
