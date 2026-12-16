import Cue.SharpShift
import Cue.CommonDen

/-! # The order-seven recurrence with rational parameter factors -/
noncomputable section
namespace Cue.SharpRec
open SharpData SharpShift ShiftTests WeakShift WeakParts TestFamily DualPoly Lowering
open ShiftIdentity (initial Tests analytic)
open scoped Topology ContDiff

variable {k : ℂ} {l r : ℝ}

def next (f : ℂ → ℝ → ℂ) (k : ℂ) (t : ℝ) :=
  ∑ i ∈ Finset.range 8, (-1:ℂ)^i * iteratedDeriv i
    (fun x => coeff k (H i) x * ((Complex.exp x ^ 2)⁻¹ * f (k-1) x)) t

theorem ready {f : ℂ → ℝ → ℂ} (h : Ready l r f) : Ready l r (next f) := by
  have hx : ContDiff ℝ ∞ (fun x : ℝ => (Complex.exp x ^ 2)⁻¹) :=
    ((Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).pow 2).inv
      (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))
  exact Ready.sum 8 (f := fun i k t => (-1:ℂ)^i * iteratedDeriv i
    (fun x => coeff k (H i) x * ((Complex.exp x ^ 2)⁻¹ * f (k-1) x)) t)
    fun i => (((h.down.mul (.rad hx)).mul (.coefficient _)).iter i).mul (.rad contDiff_const)

def step (f : Tests l r) : Tests l r := ⟨next f.val,ready f.property⟩

private theorem parts7 {φ g : ℝ → ℂ} (hk : 4 < k.re) (h : Test l r φ)
    (hg : ContDiff ℝ ∞ g) {i : ℕ} (hi : i ∈ Finset.range 8) :
    (∫ t in l..r, raw k t * ((-1:ℂ)^i * iteratedDeriv i (fun x => g x * φ x) t)) =
    (∫ t in l..r, g t * φ t * iteratedDeriv i (raw k) t) := by
  rw [parts (show i ≤ 7 by have := Finset.mem_range.mp hi;omega) (seven hk)
    (hg.mul h.1) (vanish_product h.2.1 g) (vanish_product h.2.2 g),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem descent (f : Tests l r) (hk : 4 < k.re) :
    beta k * initial f (k-1) = initial (step f) k := by
  let φ := fun x : ℝ => (Complex.exp x ^ 2)⁻¹ * f.val (k-1) x
  have hx : ContDiff ℝ ∞ (fun x : ℝ => (Complex.exp x ^ 2)⁻¹) :=
    ((Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).pow 2).inv
      (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))
  have h : Test l r φ := (f.property.down.mul (.rad hx)).2 k
  have hs (i : ℕ) := smooth k (H i)
  have hf := seven hk
  change beta k * (∫ t in l..r, raw (k-1) t * f.val (k-1) t) =
    ∫ t in l..r, raw k t * ∑ i ∈ Finset.range 8, (-1:ℂ)^i *
      iteratedDeriv i (fun x => coeff k (H i) x * φ x) t
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · have he : (∑ i ∈ Finset.range 8, ∫ t in l..r, raw k t *
        ((-1:ℂ)^i * iteratedDeriv i (fun x => coeff k (H i) x * φ x) t)) =
        ∑ i ∈ Finset.range 8, ∫ t in l..r, coeff k (H i) t * φ t * iteratedDeriv i (raw k) t :=
      Finset.sum_congr rfl fun i hi => parts7 hk h (hs i) hi
    rw [he, ← intervalIntegral.integral_finset_sum]
    · rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      have hw := congrArg (fun y => y * φ t) (sharp hk t)
      simp only [act,Finset.sum_mul] at hw
      refine Eq.trans ?_ (hw.trans ?_)
      · unfold φ
        field_simp [Complex.exp_ne_zero]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro i hi
      exact (((hs i).continuous.mul h.1.continuous).mul
        ((contDiff_nat_iff_iteratedDeriv.mp hf).1 i (by have := Finset.mem_range.mp hi;omega))).intervalIntegrable l r
  · intro i _
    exact (hf.continuous.mul (continuous_const.mul
      ((contDiff_iff_iteratedDeriv.mp ((hs i).mul h.1)).1 i le_top))).intervalIntegrable l r

theorem recurrence (f : Tests l r) (z : ℂ) (hz : 3 < z.re) :
    beta (z+1) * initial f z = initial (step f) (z+1) := by
  simpa only [add_sub_cancel_right] using
    descent (k := z+1) f (by simp; linarith)

theorem entire : Differentiable ℂ beta := by
  unfold beta ShiftIdentity.constant SharpData.factor
  fun_prop

theorem nonzero : beta 5 ≠ 0 := by
  have h : (SharpData.scale:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  unfold beta ShiftIdentity.constant SharpData.factor
  norm_num [h]

end Cue.SharpRec
