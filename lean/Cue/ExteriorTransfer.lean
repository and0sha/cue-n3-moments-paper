import Cue.ExteriorStrip

/-! # Two identity theorems in k

Continue the finite shift relation at a fixed large w, and continue
the value at each moving root after multiplication by both denominators.
Neither continuation omits resonances from its strip. -/
noncomputable section
namespace Cue.ExteriorTransfer
open Complex Filter Set MeasureTheory Cone EdgeData EdgeFactors EdgeResidue
open ResiduePhysical WeylCutoff ExteriorStrip AbsoluteForm PrincipalFinal
open scoped Topology
variable {b c : ℝ} {k w : ℂ} {n : ℕ}

theorem finite (hb : b < -9/2) (hc : 0 ≤ c) (hk : k ∈ strip b c)
    (hw : -(4*b+9)+1 < w.re) (n : ℕ) :
    CommonDen.denom (ind k) (n+1) (w-1) * mellin (physical false χ k) w =
      numerator false n k w := by
  have ha : AnalyticOnNhd ℂ
      (fun x => CommonDen.denom (ind x) (n+1) (w-1) * mellin (physical false χ x) w)
      (strip b c) := fun _ hx => ((FirstTransfer.denom_k _ _).analyticAt _).mul
        (original_k hb hc hx hw)
  have hd : AnalyticOnNhd ℂ (fun x => numerator false n x w) (strip b c) :=
    fun _ hx => num_k hb hc hx (V := fun _ => w) (differentiable_const _)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ha.eqOn_of_preconnected_of_eventuallyEq hd (connected b c)
    (show (-1/2:ℂ) ∈ strip b c by norm_num [strip]; constructor <;> linarith) ?_ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show -1 < (-1/2:ℂ).re by norm_num)] with x hx
  exact FirstTransfer.finite hx (by linarith) n

theorem cleared (hb : b < -9/2) (hc : 0 ≤ c) (hk : k ∈ strip b c) (hn : 4*(c-b) < n)
    (f : Face) : numerator false n k (root f k) * Q f k =
      tailProd f n k (root f k) * P f k := by
  have hl : AnalyticOnNhd ℂ (fun x => numerator false n x (root f x) * Q f x) (strip b c) :=
    fun x hx => (num_k hb hc hx (diff_root f) (room hc hx hn f)).mul ((analyticQ f).analyticAt x)
  have hr : AnalyticOnNhd ℂ (fun x => tailProd f n x (root f x) * P f x) (strip b c) :=
    fun x _ => ((diff_k f n).analyticAt x).mul ((analyticP f).analyticAt x)
  let a : ℂ := -1/2+I
  have ha : a ∈ strip b c := by norm_num [strip,a];constructor <;> linarith
  have hs : IsOpen (strip b c) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr (connected b c) ha ?_ hk
  filter_upwards [PrincipalRatios.opened (k := a)
    ⟨by norm_num [a],ResidueParameter.off_axis (by norm_num [a])⟩,hs.mem_nhds ha] with x hx hx'
  have he := AbsoluteFix.exterior f hx
  have hz : 0 < (root f x).re+n := lt_trans (by linarith) (room hc hx' hn f)
  rw [amp_eq false hx.1 hz (EdgeFactors.nonzero _ _ hx),answer,B,
    div_eq_div_iff (EdgeFactors.nonzero _ _ hx) (AbsoluteScale.Q_ne _ hx)] at he
  exact he.trans (mul_comm _ _)

theorem Q_ne (hk : Nonresonant k) (f : Face) : Q f k ≠ 0 := by
  intro h
  apply CompleteAbsolute.nonzero hk f
  rw [← CompleteAbsolute.convert_formula hk,B,h,div_zero]

theorem integrals (hk : Nonresonant k) (hn : bound k < n) (f : Face) :
    IntegrableOn (density false f n k) (EdgeWeak.I false) ∧
    integral false f n k = tailProd f n k (root f k) * CompleteAbsolute.exterior f k := by
  obtain ⟨hb,hc,h⟩ := contains k
  refine ⟨(shifted hb hc h (room hc h hn f)).2,?_⟩
  rw [← CompleteAbsolute.convert_formula hk,B,← mul_div_assoc,eq_div_iff (Q_ne hk f)]
  exact cleared hb hc h hn f

theorem answer_eq (hk : Nonresonant k) (hn : bound k < n) (f : Face) :
    answer false f n k = CompleteAbsolute.exterior f k := by
  change integral false f n k / tailProd f n k (root f k) = _
  rw [(integrals hk hn f).2,mul_div_cancel_left₀ _ (nonzero_of_nonresonant f n hk)]

end Cue.ExteriorTransfer
