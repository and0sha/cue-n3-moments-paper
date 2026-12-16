import Cue.EdgeShift

/-!
# Holomorphic coefficients for all three ladders of nonintegral poles
A finite formula with j additional shifts computes the j-th residue
from an absolutely convergent integral.
-/
noncomputable section
namespace Cue.EdgeSeries
open Cone Filter EdgeShift EdgeFactors EdgeData EdgeRec EdgeMellin ResidueParameter Endpoint
open scoped Topology
variable {k : ℂ} {f : Face} {j n : ℕ}

theorem numerator_k (i : Bool) (hk : -1 < k.re) (hn : 0 < (node f j k).re+((j+n:ℕ):ℝ)) :
    AnalyticAt ℂ (fun z => EdgeResidue.numerator i (j+n) z (node f j z)) k := by
  let V (z : ℂ) := node f j z-1
  have hv : Differentiable ℂ V := (diff_node f j).sub_const 1
  refine EdgeJoint.joint i (hv.add_const ((j+n+1:ℕ):ℂ)) (EdgeParams.shifted i hv (j+n+1)).1 hk ?_
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast at *
  linarith

def answer (i : Bool) (f : Face) (j : ℕ) (n : ℕ) (k : ℂ) :=
  EdgeResidue.numerator i (j+n) k (node f j k) / reduced f j n k (node f j k)

/-- This version also works on a neighborhood where the displayed
finite denominator is nonzero, even if another exponent resonates. -/
theorem formula (i : Bool) (hk : -1 < k.re) (hn : 0 < (node f j k).re+((j+n:ℕ):ℝ))
    (hd : reduced f j n k (node f j k) ≠ 0) :
    HasResidue (transform i k) (node f j k) (answer i f j n k) := by
  have ht := (EdgeShift.diff_w f j n k).analyticAt (node f j k)
  let G (w : ℂ) := EdgeResidue.numerator i (j+n) k w / reduced f j n k w
  refine ⟨G,(EdgeResidue.numerator_w i hk hn).div ht hd,rfl,?_⟩
  have hp : ∀ᶠ w in 𝓝 (node f j k), 0 < w.re + ((j+n:ℕ):ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp,
    mem_nhdsWithin_of_mem_nhds (ht.continuousAt.eventually_ne hd),
    self_mem_nhdsWithin] with w hw hw' hw₀
  have hd' : CommonDen.denom (ind k) (j+n+1) (w-1) ≠ 0 := by
    rw [EdgeShift.product f j n]
    exact mul_ne_zero (sub_ne_zero.mpr hw₀) hw'
  have h := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) (j+n+1) (w-1)
    (by rw [Complex.sub_re,Complex.one_re];push_cast at *;linarith) hd'
  rw [EdgeShift.product f j n] at h
  change EdgeResidue.numerator i (j+n) k w / reduced f j n k w = _
  rw [div_eq_iff hw',EdgeResidue.numerator,← h,transform,continued]
  ring

open Classical in
def amplitude (i : Bool) (f : Face) (j : ℕ) (k : ℂ) :=
  if h : ∃ c, HasResidue (transform i k) (node f j k) c then h.choose else 0

theorem amp_eq (i : Bool) (hk : -1 < k.re) (hn : 0 < (node f j k).re+((j+n:ℕ):ℝ))
    (hd : reduced f j n k (node f j k) ≠ 0) :
    amplitude i f j k = answer i f j n k := by
  have h' := formula i hk hn hd
  have h := Exists.intro _ h'
  rw [amplitude,dif_pos h]
  exact HasResidue.unique h.choose_spec h'

theorem residue (i : Bool) (f : Face) (j : ℕ) (hk : k ∈ domain) :
    HasResidue (transform i k) (node f j k) (amplitude i f j k) := by
  have ha := EdgeSimple.all_shifts i hk f j
  unfold amplitude node
  rw [dif_pos ha]
  exact ha.choose_spec

theorem varies (i : Bool) (f : Face) (j : ℕ) : AnalyticOnNhd ℂ (amplitude i f j) domain := by
  intro z hz
  obtain ⟨n,hm⟩ := exists_nat_gt (-(node f j z).re)
  have hn : 0 < (node f j z).re + ((j+n:ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht := (EdgeShift.diff_k f j n).analyticAt z
  have hx := EdgeShift.regular f j n hz
  have h : AnalyticAt ℂ (answer i f j n) z := (numerator_k i hz.1 hn).div ht hx
  apply h.congr
  have hp : ∀ᶠ w in 𝓝 z, 0 < (node f j w).re + ((j+n:ℕ):ℝ) :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_node f j).continuous).add continuous_const)).mem_nhds hn
  filter_upwards [hp,ht.continuousAt.eventually_ne hx,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

theorem leading (i : Bool) (f : Face) (hk : k ∈ domain) :
    amplitude i f 0 k = EdgeResidue.amplitude i f k := by
  have ha := residue i f 0 hk
  simp only [node,Nat.cast_zero,sub_zero] at ha
  exact ha.unique (EdgeResidue.residue i f hk)

end Cue.EdgeSeries
