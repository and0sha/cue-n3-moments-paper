import Cue.CrossDen

/-! # The pair coefficient vanishes at natural k
The Weyl integral is smooth through the wall here. Its cutoff transform
cannot have a pole at the nonintegral pair exponent. -/
noncomputable section
namespace Cue.CrossNatural
open Complex Filter MeasureTheory Set Cone ResiduePhysical EdgeResidue
open ResidueWindow Endpoint Frobenius
open scoped Topology ContDiff

variable {s : ℝ} {k : ℂ}

theorem smooth (n : ℕ) (hs : 0 < s) : ContDiffAt ℝ ∞ (Physical.original n) s := by
  let t (x : ℝ) := -Real.log x
  have ht : ContDiffAt ℝ ∞ t s := (contDiffAt_id.log hs.ne').neg
  have h : ContDiffAt ℝ ∞ (fun x => Haar.moment (t x) n * (9:ℂ)^n * (x:ℂ)^(2*n)) s :=
    ((((Integer.moment_analytic n (t s)).contDiffAt.comp s ht)).mul contDiffAt_const).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.pow _)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with x hx
  have hx' : 0 < x := hx
  unfold t
  rw [Physical.moment_eq,neg_neg,Real.exp_neg,Real.exp_log hx',ofReal_inv,
    Complex.cpow_neg,Complex.cpow_natCast,Complex.cpow_ofNat_mul,Complex.cpow_natCast,inv_pow,inv_pow,mul_comm (2:ℕ),pow_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hx'.ne']

def localize (i : Bool) (n : ℕ) (t : ℝ) :=
  WeylCutoff.χ t * WeylCutoff.χ (-t) * Physical.original n (1 + sign i*t)

theorem localized (i : Bool) (n : ℕ) : ContDiff ℝ ∞ (localize i n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x < -1/2
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [localize,WeylCutoff.away (show 1/2 ≤ -t by linarith)]
  by_cases h' : 1/2 < x
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h'] with t ht
    simp [localize,WeylCutoff.away (le_of_lt ht)]
  have hp : 0 < 1 + sign i*x := by cases i <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;> linarith
  exact (WeylCutoff.smooth.contDiffAt.mul (WeylCutoff.smooth.contDiffAt.comp x
    contDiffAt_id.neg)).mul ((smooth n hp).comp x (f := fun y => 1 + sign i*y) (by fun_prop))

theorem equality (i : Bool) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    mode 0 (localize i n) t = physical i WeylCutoff.χ n t := by
  have hx : WeylCutoff.χ (-t) = 1 := by
    simp [WeylCutoff.χ];linarith
  by_cases h : t ≤ 1
  · simp [mode,localize,physical,Strip.physical,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,h⟩),hx]
  · simp [mode,physical,Strip.physical,
      indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h' => h h'.2),
      WeylCutoff.away (show 1/2 ≤ t by linarith)]

theorem no_pole (i : Bool) (n : ℕ) :
    HasResidue (EdgeMellin.transform i n) (w₂ n) 0 := by
  have hk : -1 < (n:ℂ).re := by rw [Complex.natCast_re];linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : continued 0 (localize i n) =ᶠ[𝓝 1] EdgeMellin.transform i n := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    have hw' : 0 < w.re := hw
    rw [← (mode_mellin (p := 0) (localized i n) (by simpa using hw')).2,
      ← (actual i hk hw').2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [equality i n t ht]
  have hh := continue_on isPreconnected_univ
    (mode_meromorphic 0 (localized i n)).meromorphicOn
    (EdgeMellin.meromorphic i hk).meromorphicOn (mem_univ 1) he (mem_univ (w₂ n))
  refine Connection.congr_residue (mode_off (localized i n) ?_) hh
  intro j h
  have h' := congrArg Complex.re h
  norm_num [w₂] at h'
  have e : 2*(j:ℝ) = 4*(n:ℝ)+5 := by linarith
  have e' : 2*j = 4*n+5 := by exact_mod_cast e
  omega

end Cue.CrossNatural
