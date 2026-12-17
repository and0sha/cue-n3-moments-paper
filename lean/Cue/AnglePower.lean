import Cue.AngleField

/-! # Differentiation of the power and two angular transport identities -/
noncomputable section
namespace Cue.AnglePower
open ZeroLocus Torus Complex AngleSmooth AngleCubic AngleField
open scoped ContDiff ComplexConjugate

def K (R : ℝ → ℝ) (k : ℂ) := kernel k 0 0 ∘ P R
def L (R : ℝ → ℝ) (k : ℂ) (p : Point) := K R k p * conj (P R p)

variable {R : ℝ → ℝ} {k : ℂ} {m : ℕ}

theorem value (R : ℝ → ℝ) (k : ℂ) (p : Point) :
    K R k p = ((‖P R p‖^2 : ℝ) : ℂ)^k := by
  simp only [K,Function.comp_apply,kernel,mul_conj,← Complex.sq_norm,pow_zero,one_mul,div_one]

theorem smooth (h : Path R) (hk : (m:ℝ) < 2*k.re) : ContDiff ℝ m (K R k) :=
  (kernel_contDiff (k := k) (i := 0) (j := 0) (n := m) (by simpa using hk)).comp
    (contDiff_infty.mp (nice h).smooth m)

theorem per (h : Path R) (k : ℂ) (i : Fin 3) : Function.Periodic (K R k) (step i) :=
  fun p => congrArg (kernel k 0 0) ((nice h).per i p)

theorem up (R : ℝ → ℝ) (hk : 0 < k.re) (p : Point) :
    K R (k+1) p = K R k p * (P R p * conj (P R p)) := by
  simp only [K,Function.comp_apply,kernel,pow_zero,one_mul,div_one]
  by_cases hp : P R p = 0
  · simp only [hp,zero_mul,mul_zero]
    apply zero_cpow
    intro e
    have h := congrArg Complex.re e
    simp only [add_re,one_re,zero_re] at h
    linarith
  rw [cpow_add _ _ (mul_ne_zero hp ((map_ne_zero _).mpr hp)),cpow_one]

theorem D_apply (hk : 0 < k.re) (a w : ℂ) :
    D (k+1) 0 0 a w = (k+1)*kernel k 0 0 a * (w*conj a+a*conj w) := by
  have hn : k+1 ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    simp only [add_re,one_re,zero_re] at h
    linarith
  simp only [D,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,conjCLE_apply,
    smul_eq_mul,Nat.cast_zero,sub_zero,kernel,pow_zero,pow_one,zero_add,one_mul,mul_one,div_one]
  by_cases ha : a = 0
  · simp [ha,zero_cpow hn]
  have hc : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [cpow_add _ _ (mul_ne_zero ha hc),cpow_one]
  field_simp

theorem direction (h : Path R) (hk : 0 < k.re) (p v : Point) :
    fderiv ℝ (K R (k+1)) p v = (k+1)*K R k p *
      (fderiv ℝ (P R) p v * conj (P R p)+P R p * conj (fderiv ℝ (P R) p v)) := by
  have e := kernel_hasFDerivAt (k := k+1) (i := 0) (j := 0)
    (by simp only [Nat.cast_zero,add_re,one_re];linarith) (P R p)
  rw [K,(e.comp p ((nice h).diff p).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,D_apply hk]
  rfl

theorem action (h : Path R) (hk : 0 < k.re) (Y : Vec) (p : Point) :
    act Y (K R (k+1)) p = (k+1)*K R k p *
      (act Y (P R) p * conj (P R p)+P R p * act Y (fun q => conj (P R q)) p) := by
  simp only [act,ang_star (nice h)]
  simp only [dAngle,direction h hk,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem on_K (h : Path R) (hk : 0 < k.re) (p : Point) :
    act (V R) (K R (k+1)) p = (k+1)*L R k p - (k+1)*K R (k+1) p*g R p := by
  rw [action h hk,first h,second h,up R hk]
  unfold L
  ring

theorem on_L (h : Path R) (hk : 1 < k.re) (p : Point) :
    act (U R) (L R k) p = (k+1)*K R k p - (k+1)*L R k p*conj (g R p) := by
  have ha : 0 < (k-1).re := by rw [sub_re,one_re];linarith
  have hc : ContDiff ℝ 1 (K R k) := smooth (m := 1) h (by norm_num;linarith)
  have e : act (U R) (L R k) p = act (U R) (K R k) p * conj (P R p)
      + K R k p * act (U R) (fun q => conj (P R q)) p := by
    unfold L
    simp only [act,ang_mul _ (hc.differentiable_one p) ((nice h).star.diff p),
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e₁ := action h ha (U R) p
  have e₂ := up R ha p
  rw [sub_add_cancel,third h,fourth h] at e₁
  rw [sub_add_cancel] at e₂
  rw [e,e₁,fourth h,L,e₂]
  ring

end Cue.AnglePower
