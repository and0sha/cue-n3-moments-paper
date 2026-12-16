import Cue.EdgeParams
import Cue.EdgeFactors
import Cue.EdgeJoint

/-!
# The leading physical Mellin residues are holomorphic functions of k
A common finite number of shifts on a parameter neighborhood expresses
each leading residue as an absolutely convergent integral divided by
a nonvanishing polynomial. No Frobenius input is used here.
-/
noncomputable section
namespace Cue.EdgeResidue
open Cone EdgeData EdgeFactors EdgeRec EdgeMellin ResidueParameter
open Endpoint Filter ResiduePhysical WeylCutoff
open scoped Topology

variable {i : Bool} {k w : ℂ} {f : Face} {n : ℕ}

/-- The initial integrals genuinely converge on the full right half-plane. -/
theorem actual (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    HasMellin (physical i χ k) w (transform i k w) := by
  obtain ⟨G,_,ha,hg⟩ := continuation i (k := (k.re:ℂ)) hk
  exact MellinPositive.agrees hk ⟨G,ha,hg⟩
    ⟨fun _ h => EdgeMellin.analytic i hk h,fun _ h => agreement i k h⟩ hw

def numerator (i : Bool) (n : ℕ) (k w : ℂ) :=
  initial k ((EdgeRec.next k)^[n+1] (profile i)) (w-1+((n+1:ℕ):ℂ))

theorem numerator_w (i : Bool) (hk : -1 < k.re) (hn : 0 < w.re+n) :
    AnalyticAt ℂ (numerator i n k) w := by
  have h := CommonDen.numerator (initial (i := i) k) (EdgeRec.next k)
    (EdgeRec.analytic hk) (n+1) (w-1)
    (by rw [Complex.sub_re,Complex.one_re];push_cast;linarith) (profile i)
  exact h.comp (f := fun z => z-1) (analyticAt_id.sub analyticAt_const)

theorem numerator_k (i : Bool) (hk : -1 < k.re) (hn : 0 < (root f k).re+n) :
    AnalyticAt ℂ (fun z => numerator i n z (root f z)) k := by
  let V (z : ℂ) := root f z-1
  have hv : Differentiable ℂ V := (diff_root f).sub_const 1
  refine EdgeJoint.joint i (hv.add_const ((n+1:ℕ):ℂ)) (EdgeParams.shifted i hv (n+1)).1 hk ?_
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast
  linarith

def answer (i : Bool) (f : Face) (n : ℕ) (k : ℂ) :=
  numerator i n k (root f k) / tailProd f n k (root f k)

/-- This version also works on a neighborhood where the displayed
finite denominator is nonzero, even if another exponent resonates. -/
theorem formula (i : Bool) (hk : -1 < k.re) (hn : 0 < (root f k).re+n)
    (hd : tailProd f n k (root f k) ≠ 0) :
    HasResidue (transform i k) (root f k) (answer i f n k) := by
  have ht := (diff_w f n k).analyticAt (root f k)
  let G (w : ℂ) := numerator i n k w / tailProd f n k w
  refine ⟨G,(numerator_w i hk hn).div ht hd,rfl,?_⟩
  have hp : ∀ᶠ w in 𝓝 (root f k), 0 < w.re + (n:ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp,
    mem_nhdsWithin_of_mem_nhds (ht.continuousAt.eventually_ne hd),
    self_mem_nhdsWithin] with w hw hw' hw₀
  have hd' : CommonDen.denom (ind k) (n+1) (w-1) ≠ 0 := by
    rw [product f]
    exact mul_ne_zero (sub_ne_zero.mpr hw₀) hw'
  have h := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) (n+1) (w-1)
    (by rw [Complex.sub_re,Complex.one_re];push_cast;linarith) hd'
  rw [product f] at h
  change numerator i n k w / tailProd f n k w = _
  rw [div_eq_iff hw',numerator,← h,transform,continued]
  ring

open Classical in
def amplitude (i : Bool) (f : Face) (k : ℂ) :=
  if h : ∃ c, HasResidue (transform i k) (root f k) c then h.choose else 0

theorem amp_eq (i : Bool) (hk : -1 < k.re) (hn : 0 < (root f k).re+n)
    (hd : tailProd f n k (root f k) ≠ 0) :
    amplitude i f k = answer i f n k := by
  have h' := formula i hk hn hd
  have h := Exists.intro _ h'
  rw [amplitude,dif_pos h]
  exact HasResidue.unique h.choose_spec h'

theorem residue (i : Bool) (f : Face) (hk : k ∈ domain) :
    HasResidue (transform i k) (root f k) (amplitude i f k) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-(root f k).re)
  have hn : 0 < (root f k).re + m := by linarith
  rw [amp_eq i hk.1 hn (nonzero f m hk)]
  exact formula i hk.1 hn (nonzero f m hk)

theorem varies (i : Bool) (f : Face) : AnalyticOnNhd ℂ (amplitude i f) domain := by
  intro z hz
  obtain ⟨n,hm⟩ := exists_nat_gt (-(root f z).re)
  have hn : 0 < (root f z).re + n := by linarith
  have ht := (diff_k f n).analyticAt z
  have hx := nonzero f n hz
  have h : AnalyticAt ℂ (answer i f n) z := (numerator_k i hz.1 hn).div ht hx
  apply h.congr
  have hp : ∀ᶠ w in 𝓝 z, 0 < (root f w).re + n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root f).continuous).add continuous_const)).mem_nhds hn
  filter_upwards [hp,ht.continuousAt.eventually_ne hx,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

end Cue.EdgeResidue
