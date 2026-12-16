import Cue.InnerCutoff
import Cue.Models
import Cue.ConeOuter

/-!
# Matching the scaled cutoff to the outer coordinate

The complement of χ is a smooth multiplier in ξ = q/ρ, supported
where ξ ≤ 1/3. On either face the sum of the inner coefficient and
the complementary model integral is the full Gamma expression.
-/
noncomputable section
namespace Cue.InnerPartition

open Set Filter MeasureTheory Mellin InnerFactor InnerCutoff InnerAnalytic
open scoped Topology ContDiff

def outer (ξ : ℝ) : ℂ := if ξ = 0 then 1 else 1 - χ (ξ⁻¹,0)

theorem small {ξ : ℝ} (h : |ξ| ≤ 1/4) : outer ξ = 1 := by
  by_cases hz : ξ = 0
  · simp [outer,hz]
  have hh : 4 ≤ |ξ⁻¹| := by
    rw [abs_inv,← one_div,le_div_iff₀ (abs_pos.mpr hz)]
    linarith
  have hx : 4^2 ≤ (ξ⁻¹)^2+(0:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num) hh 2
  rw [outer,if_neg hz,InnerCutoff.zero (z := (ξ⁻¹,0)) hx,sub_zero]

theorem large {ξ : ℝ} (h : 1/3 ≤ ξ) : outer ξ = 0 := by
  have hp : 0 < ξ := by linarith
  have hh : ξ⁻¹ ≤ 3 := by rw [← one_div,div_le_iff₀ hp]; linarith
  have hx : (ξ⁻¹)^2+(0:ℝ)^2 ≤ 3^2 := by
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hh 2
  rw [outer,if_neg hp.ne',InnerCutoff.one (z := (ξ⁻¹,0)) hx,sub_self]

theorem smooth_outer : ContDiff ℝ ∞ outer := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    apply (contDiffAt_const (c := (1:ℂ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -(1/4:ℝ)<0 by norm_num) (show (0:ℝ)<1/4 by norm_num)] with x hx
    exact small (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hc : ContDiffAt ℝ ∞ (fun x : ℝ => 1 - χ (x⁻¹,0)) ξ :=
    contDiffAt_const.sub (InnerCutoff.smooth.contDiffAt.comp _
      ((contDiffAt_id.inv h).prodMk contDiffAt_const))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h] with y hy
  exact if_neg hy

theorem partition {ξ u t : ℝ} (hξ : 0 < ξ) (ht : u^2+t^2=1) :
    χ (u/ξ,t/ξ) + outer ξ = 1 := by
  have he : χ (u/ξ,t/ξ) = χ (ξ⁻¹,0) := by
    simp [χ,div_pow,← add_div,ht,one_div]
  rw [outer,if_neg hξ.ne',he,add_sub_cancel]

def sign (i : Bool) : ℝ := if i then -1 else 1

def model (i : Bool) (k w : ℂ) := scaledKernel k w 6 (Models.side i)

def tail (i : Bool) (k w : ℂ) := fun z => (1-χ z) * model i k w z

theorem complement (i : Bool) (k w : ℂ) {ξ u t : ℝ} (hξ : 0 < ξ) (ht : u^2+t^2=1) :
    tail i k w (u/ξ,t/ξ) = outer ξ * model i k w (u/ξ,t/ξ) := by
  exact congrArg (fun x => x * model i k w (u/ξ,t/ξ))
    (sub_eq_of_eq_add' (partition hξ ht).symm)

theorem matching (i : Bool) {k w : ℂ} (hk : -1 < k.re) (hw : 0 < w.re)
    (ht : w.re < -2*k.re-1) {b : Z} (hb : b ∈ params) (hf : b.1=0 ∨ b.2=0) :
    Integrable (tail i k w) halfPlane ∧
    coeff bare (sign i) b 0 (k,w) + (∫ z, tail i k w z ∂halfPlane) =
      Models.continued i 6 k w := by
  obtain ⟨hm,he⟩ := Models.original i (show (0:ℝ)<6 by norm_num) hk hw ht
  have hi : Integrable (fun z => χ z * model i k w z) halfPlane :=
    hm.bdd_mul InnerCutoff.smooth.continuous.measurable.aestronglyMeasurable
      (c := 1) (Eventually.of_forall cutoff.bound)
  have ht' : Integrable (tail i k w) halfPlane :=
    (hm.sub hi).congr (Eventually.of_forall fun z => by simp [tail,model,sub_mul])
  have hs : (fun x => 1 + sign i * x) = Models.side i := by
    funext x
    cases i <;> simp [Models.side,sign,sub_eq_add_neg]
  refine ⟨ht',?_⟩
  rw [leading hb hf,hs,← he]
  change (∫ z, χ z * model i k w z ∂halfPlane) + _ = _
  rw [← integral_add hi ht']
  unfold Strip.H
  apply integral_congr_ae
  filter_upwards with z
  simp only [tail,model]
  ring

/-- The complete overlap 3 ≤ ρ/q ≤ 4 stays inside the open domain
of the regular outer factor. -/
theorem valid {σ a v ρ ξ u t : ℝ} (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hr : ρ ∈ Icc (0:ℝ) (1/4))
    (hξ : ξ ∈ Icc (0:ℝ) (1/3)) (hu : 0 ≤ u) (ht : u^2+t^2 = 1) :
    ConeOuter.Valid σ u t ((a,v),ρ,ξ) := by
  obtain ⟨hd,h₀,h₁,_⟩ := ConeOuter.valid_box hs ha hv hr
    (show (0:ℝ) ∈ Icc (0:ℝ) (1/4) by norm_num) hu ht
  refine ⟨hd,h₀,h₁,norm_pos_iff.mpr ?_⟩
  change ConeBounds.normalized σ a v ρ ξ u t ≠ 0
  intro h
  have h₀' : t = 0 := congrArg Complex.re h
  have hm : ConeBounds.direction σ a v ρ ξ u t = 0 := congrArg Complex.im h
  subst t
  have h₁' : u = 1 := by nlinarith
  subst u
  have hx : 1/2 ≤ 1 + σ*a*ρ*TripleCone.B σ a v ρ := by
    rcases hr.1.eq_or_lt with hr' | hr'
    · subst ρ
      norm_num
    apply le_of_mul_le_mul_left _ hr'
    convert (ConeBounds.adjustment_range hs ha hv hr).1 using 1
    · ring
    · unfold TripleCone.adjust
      ring
  simp only [ConeBounds.direction,mul_one,one_pow,mul_zero,zero_mul,add_zero] at hm
  rcases hs with rfl | rfl <;> linarith [hξ.1,hξ.2]

end Cue.InnerPartition
