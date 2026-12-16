import Cue.CrossZero
import Cue.LimitFill

/-! # The fixed Mellin disk at k = 0 for the triple face
The center value is zero by the vanishing of the positive Taylor
coefficients of the constant moment. On its boundary one only needs
the denominator to stay nonzero along the circle. -/
noncomputable section
namespace Cue.LastCenter
open Filter Metric EdgeFactors EdgeResidue CrossCircle CrossParam LimitFill
open scoped Topology

variable {R : ℝ} {j : ℕ} {f : Face} {w : ℂ}

theorem off (i : Bool) (hs : R ≤ 1/2) (hw : w ∈ closedBall (-(j:ℂ)) R)
    (hd : tailProd f (j+1) 0 w ≠ 0) :
    AnalyticAt ℂ (M i f (j+1) 0) w :=
  (numerator_w i (by norm_num) (CrossCompare.half (closedBall_subset_closedBall hs hw))).div
    ((diff_w f _ 0).analyticAt _) hd

theorem center (i : Bool) (hr : 0 < R) (hs : R ≤ 1/2)
    (hd : ∀ w ∈ closedBall (-(↑(9:ℕ):ℂ)) R, w ≠ -↑(9:ℕ) → tailProd .triple 10 0 w ≠ 0) :
    AnalyticOnNhd ℂ (fill (M i .triple 10 0)) (closedBall (-(↑(9:ℕ):ℂ)) R) ∧
      fill (M i .triple 10 0) (-↑(9:ℕ)) = 0 := by
  obtain ⟨g,hg,h₀,he⟩ := CrossZero.no_pole i 9 (by norm_num)
  have hh : M i .triple 10 0 =ᶠ[𝓝[≠] (-↑(9:ℕ):ℂ)] g := by
    filter_upwards [CrossCenter.formula (by norm_num) hd hr i,he] with w hw he'
    rw [hw,he',show root .triple 0 = -↑(9:ℕ) by norm_num [root,Cone.w₄]]
  refine ⟨?_,(value hg hh).trans h₀⟩
  intro w hw
  by_cases h : w = -↑(9:ℕ)
  · subst w; exact analytic ⟨g,hg,hh⟩
  exact analytic ⟨_,off i hs hw (hd _ hw h),EventuallyEq.refl _ _⟩

theorem circle (i : Bool) (hr : 0 < R) (hs : R ≤ 1/2)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) 0 w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ w ∈ sphere (-(j:ℂ)) R,
      ‖M i f (j+1) z w - fill (M i f (j+1) 0) w‖ ≤ B * ‖z‖ := by
  obtain ⟨U,A,hU,hu,hk',hu'⟩ := SeriesBound.bound i (k := 0) (by norm_num) (SeriesMatch.one j)
  have ne (w : ℂ) (hw : w ∈ sphere (-(j:ℂ)) R) : tailProd f (j+1) 0 w ≠ 0 :=
    hd w (sphere_subset_closedBall hw) (dist_pos.mp (show 0 < dist w (-↑j) by rwa [mem_sphere.mp hw]))
  have ht : ∀ᶠ z in 𝓝 (0:ℂ), ∀ w ∈ sphere (-(j:ℂ)) R, tailProd f (j+1) z w ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    exact ((continuous_tail f (j+1)).continuousAt (x := (0,w))).eventually_ne (ne w hw)
  obtain ⟨D,hD⟩ := inverse f (j+1) ne
  obtain ⟨r,hr₁,hmem⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr (hU.mem_nhds hu)).and (ht.and hD))
  refine ⟨(A*D+A*D)/r,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hr₁)]
    with z hz hz' w hw
  have hw' := sphere_subset_closedBall hw
  have hm := closedBall_subset_closedBall hs hw'
  rw [equal (off i hs hw' (ne _ hw)),← div_le_iff₀ (norm_pos_iff.mpr (show z ≠ 0 from hz)),
    ← norm_div]
  suffices h : ‖(M i f (j+1) z w - M i f (j+1) 0 w)/(z-0)‖ ≤ (A*D+A*D)/r by
    simpa using h
  refine lipschitz (F := fun x => M i f (j+1) x w) hr₁ ?_ ?_ hz' hz
  · intro x hx
    obtain ⟨h,h',_⟩ := hmem hx
    exact (SeriesBound.hol i (hk' x h) (CrossCompare.half hm)).div
      ((diff_tail f (j+1) w).analyticAt x) (h' _ hw)
  · intro x hx
    obtain ⟨h,_,h'⟩ := hmem hx
    change ‖M i f (j+1) x w‖ ≤ _
    rw [M,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hu' x h w hm) (h' _ hw) (norm_nonneg _) ((norm_nonneg _).trans (hu' x h w hm))

theorem uniform (i : Bool) (hr : 0 < R) (hs : R ≤ 1/2)
    (hd : ∀ w ∈ closedBall (-(↑(9:ℕ):ℂ)) R, w ≠ -↑(9:ℕ) → tailProd .triple 10 0 w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ w ∈ sphere (-(↑(9:ℕ):ℂ)) R,
      ‖M i .triple 10 z w - fill (M i .triple 10 0) w‖ ≤ B * ‖z‖ :=
  circle i hr hs hd

end Cue.LastCenter
