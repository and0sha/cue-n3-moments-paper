import Cue.ExteriorCircle

/-! # A normalized numerator holomorphic even at a zero of the leading scalar

The moving Cauchy average has two evaluations. Far to the right it is
the monic denominator times the actual Mellin integral. At a leading
root it is the monic remaining product times the gamma quotient,
provided the latter has a nonvanishing denominator. -/
noncomputable section
namespace Cue.ExteriorAverage
open Complex Filter Metric Set MeasureTheory EdgeFactors EdgeResidue ExteriorMonic
open ExteriorStrip ExteriorEstimate AbsoluteForm ResidueWindow ExteriorCircle
open ResiduePhysical WeylCutoff EdgeMellin
open scoped Topology

variable {k w : ℂ} {R : ℝ} {f : Face} {n : ℕ}

def integrand (f : Face) (k : ℂ) (n : ℕ) (w z : ℂ) :=
  numerator false n z (move f k w z) * (scalar z ^ (n+1))⁻¹

def N (f : Face) (k : ℂ) (R : ℝ) (n : ℕ) (w : ℂ) :=
  Real.circleAverage (integrand f k n w) k R

theorem analytic (h : Disc f k R) (hw : w ∈ window k n) :
    AnalyticAt ℂ (N f k R n) w := by
  obtain ⟨hb,hc,_⟩ := contains k
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp ((open_region _).mem_nhds hw)
  have hu := (isCompact_sphere k R)
  have hx : sphere k R ⊆ closedBall k R := sphere_subset_closedBall
  obtain ⟨C,hC⟩ := ExteriorEstimate.bound (f := f) (k := k) (n := n)
    hb hc hu (isCompact_closedBall w r) (hx.trans h.inside)
    (fun _ hz _ hv => ExteriorCircle.room h (hi hv) (hx hz))
  have ht : ContinuousOn (fun z => (scalar z ^ (n+1))⁻¹) (sphere k R) :=
    (diff.continuous.pow _).continuousOn.inv₀ fun z hz => pow_ne_zero _ (h.avoid z hz)
  obtain ⟨E,hE⟩ := hu.exists_bound_of_continuousOn ht
  refine average (F := integrand f k n) (C := C*E) h.pos isOpen_ball (mem_ball_self hr) ?_ ?_ ?_
  · intro v hv
    refine ContinuousOn.mul ?_ ht
    intro z hz
    exact (num_k hb hc (h.inside (hx hz)) (slope f k v)
      (ExteriorCircle.room h (hi (ball_subset_closedBall hv)) (hx hz))).continuousAt.continuousWithinAt
  · intro z hz v hv
    have ha := (ExteriorStrip.shifted hb hc (h.inside (hx hz))
      (ExteriorCircle.room h (hi (ball_subset_closedBall hv)) (hx hz))).1
    exact ((ha.differentiableAt.comp v
      (differentiableAt_id.add_const (root f z-root f k))).mul_const _).differentiableWithinAt
  intro z hz v hv
  rw [integrand,norm_mul]
  have hf := hC z hz v (ball_subset_closedBall hv)
  exact mul_le_mul hf (hE z hz) (norm_nonneg _) ((norm_nonneg _).trans hf)

theorem original (h : Disc f k R) (hw : threshold k+1 < w.re) :
    AnalyticOnNhd ℂ (fun z => mellin (physical false χ z) (move f k w z)) (closedBall k R) := by
  obtain ⟨hb,hc,_⟩ := contains k
  simp_rw [← initial_eq]
  intro z hz
  refine (FirstJoint.weighted (k := z) (V := fun z => move f k w z-1)
    (H := fun z => (profile false).val (move f k w z-1))
    hb hc differentiable_id ((slope f k w).sub_const 1) (profile false).property.1
    (h.inside hz).1 (h.inside hz).2 ?_).1
  rw [sub_re,one_re,move,add_re]
  unfold threshold at hw
  linarith [h.shift z hz]

theorem high (h : Disc f k R) (hw : threshold k+1 < w.re) (n : ℕ) :
    N f k R n w = D (n+1) k w * mellin (physical false χ k) w := by
  obtain ⟨hb,hc,_⟩ := contains k
  let G (z : ℂ) := D (n+1) z (move f k w z) * mellin (physical false χ z) (move f k w z)
  have ha : AnalyticOnNhd ℂ G (closedBall k R) :=
    fun z hz => ((family (n+1) differentiable_id (slope f k w)).analyticAt z).mul
      (original h hw z hz)
  have he : EqOn (integrand f k n w) G (sphere k R) := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have hv : -(4*lower k+9)+1 < (move f k w z).re := by
      rw [move,add_re]
      unfold threshold at hw
      linarith [h.shift z hz']
    unfold integrand G
    rw [← ExteriorTransfer.finite hb hc (h.inside hz') hv n,scale]
    have hn := h.avoid z hz
    field_simp
  simpa only [N,G,ExteriorEstimate.center] using mean h.pos ha he

theorem value (h : Disc f k R) (hq : Q f k ≠ 0) (hn : ExteriorStrip.bound k < n) :
    N f k R n (root f k) = tail f n k (root f k) * B f k := by
  obtain ⟨hb,hc,_⟩ := contains k
  let G (z : ℂ) := tail f n z (root f z) * B f z
  have ha : AnalyticOnNhd ℂ G (closedBall k R) :=
    fun z hz => ((moving f n).analyticAt z).mul
      (((analyticP f).analyticAt z).div ((analyticQ f).analyticAt z) (h.regular hq z hz))
  refine mean h.pos ha ?_
  intro z hz
  have hz' := sphere_subset_closedBall hz
  have he := ExteriorTransfer.cleared hb hc (h.inside hz') hn f
  rw [scale_tail] at he
  have h₁ := h.avoid z hz
  have h₂ := h.regular hq z hz'
  unfold integrand G B
  rw [move,add_sub_cancel]
  field_simp
  linear_combination he

end Cue.ExteriorAverage
