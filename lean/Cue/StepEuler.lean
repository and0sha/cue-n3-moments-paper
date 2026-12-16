import Cue.StepRaw

/-! Multiplication by powers of u−1 regularizes the Euler derivatives. -/
noncomputable section
namespace Cue.StepEuler
open StepTable StepRaw Filter Set Complex WeakShift
open scoped Topology ContDiff

def raise (r : ℂ) (f : ℝ → ℂ) (x : ℝ) :=
  (1+(x:ℂ)) * (r * f x + x * deriv f x)

def layers (k : ℂ) (c : Table) : ℕ → Table
  | 0 => c
  | j+1 => fun s => raise (a k s-j) (layers k c j s)

variable {k : ℂ} {i : Bool} {c : Table} {t : ℝ}

theorem raise_smooth {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) (r : ℂ) :
    ContDiff ℝ ∞ (raise r f) :=
  (contDiff_const.add ofRealCLM.contDiff).mul ((contDiff_const.mul h).add
    (ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp h).2))

theorem good (h : Smooth c) (k : ℂ) (j : ℕ) : Smooth (layers k c j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact fun s => raise_smooth (ih s) _

def rel (j : ℕ) (i : Bool) (t : ℝ) (u v : ℂ) :=
  v / ((t:ℂ)*(1+(X i t:ℂ))) + j*u/(t:ℂ)

theorem basic (r : ℂ) {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) (ht : 0 < t)
    (hu : 0 < 1+X i t) (j : ℕ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^r * f (X i t))
      (rel j i t ((t:ℂ)^r * f (X i t)) ((t:ℂ)^r * raise (r-j) f (X i t))) t := by
  have hd : HasDerivAt (fun y : ℝ => (y:ℂ)^r) (r*(t:ℂ)^(r-1)) t := by
    by_cases hz : r = 0
    · simpa [hz] using hasDerivAt_const t (1:ℂ)
    exact hasDerivAt_ofReal_cpow_const ht.ne' hz
  have hf := ((contDiff_infty_iff_deriv.mp h).1 (X i t)).hasDerivAt
  have hx : HasDerivAt (X i) (τ i) t := by simpa [X] using (hasDerivAt_id' t).const_mul (τ i)
  have hn : (1:ℂ)+(X i t:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  apply (hd.fun_mul (hf.scomp t hx)).congr_deriv
  simp only [rel,raise,Function.comp_apply,real_smul,cpow_sub _ _ ht',cpow_one]
  field_simp
  unfold X
  push_cast
  ring

theorem total_deriv (h : Smooth c) (ht : 0 < t) (hu : 0 < 1+X i t) (j : ℕ) :
    HasDerivAt (total i k (layers k c j))
      (rel j i t (total i k (layers k c j) t) (total i k (layers k c (j+1)) t)) t := by
  have hb (s : Slot) := basic (a k s) (good h k j s) ht hu j
  apply ((((hb none).fun_add (hb (some .triple))).fun_add
    (hb (some .radial))).fun_add (hb (some .pair))).congr_deriv
  simp only [rel,total,combine,layers]
  ring

def actual (i : Bool) (k : ℂ) (j : ℕ) (t : ℝ) :=
  (X i t:ℂ)^j * D * iteratedDeriv j (raw k) (L i t)

theorem actual_deriv (hk : 4 < k.re) (ht : 0 < t) (hu : 0 < 1+X i t)
    {j : ℕ} (hj : j < 7) :
    HasDerivAt (actual i k j) (rel j i t (actual i k j t) (actual i k (j+1) t)) t := by
  have hf : DifferentiableAt ℝ (iteratedDeriv j (raw k)) (L i t) := by
    rw [← differentiableWithinAt_univ,← iteratedDerivWithin_univ]
    exact (SharpShift.seven hk).contDiffAt.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast hj) (by simp)
  have hx : HasDerivAt (X i) (τ i) t := by simpa [X] using (hasDerivAt_id' t).const_mul (τ i)
  have hl : HasDerivAt (L i) (τ i/(1+X i t)) t := (hx.const_add 1).log hu.ne'
  have hn : (1:ℂ)+(X i t:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  apply (((hx.ofReal_comp.fun_pow j).mul_const D).fun_mul (hf.hasDerivAt.scomp t hl)).congr_deriv
  simp only [real_smul,actual,rel,iteratedDeriv_succ,ofReal_div,ofReal_add,ofReal_one,Function.comp_apply]
  field_simp
  unfold X
  push_cast
  cases j <;> simp only [Nat.cast_succ,Nat.add_sub_cancel,Nat.cast_zero,pow_succ] <;> ring

theorem iterate (hk : 4 < k.re) (h : Smooth c)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), D * raw k (L i t) = total i k c t) (j : ℕ) (hj : j ≤ 7) :
    actual i k j =ᶠ[𝓝[>] 0] total i k (layers k c j) := by
  induction j with
  | zero => simpa only [actual,iteratedDeriv_zero,pow_zero,one_mul,layers,EventuallyEq] using he
  | succ j ih =>
    have hh := ih (by omega)
    have hu : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+X i t :=
      (show Continuous (fun t => 1+X i t) by unfold X;fun_prop).continuousAt.eventually
        (lt_mem_nhds (show 0 < 1+X i 0 by simp [X]))
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,hh,
      eventually_eventually_nhdsWithin.mpr hh] with t ht hu' hv hm
    have hm' : actual i k j =ᶠ[𝓝 t] total i k (layers k c j) := by
      exact (eventually_nhdsWithin_iff.mp hm).mp ((eventually_mem_set.mpr (isOpen_Ioi.mem_nhds ht)).mono fun _ h h' => h' h)
    have hd := ((actual_deriv hk ht hu' (show j < 7 by omega)).congr_of_eventuallyEq hm'.symm).unique
      (total_deriv h ht hu' j)
    rw [rel,rel,hv,add_left_inj] at hd
    exact (div_left_inj' (mul_ne_zero (ofReal_ne_zero.mpr (show 0 < t from ht).ne')
      (show (1:ℂ)+(X i t:ℂ) ≠ 0 by exact_mod_cast hu'.ne'))).mp hd

end Cue.StepEuler
