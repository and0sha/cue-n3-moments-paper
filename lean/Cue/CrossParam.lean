import Cue.CrossMoving

/-! # Comparing the shifted quotients on a fixed circle
Two applications of the maximum principle, first in the exponent k
and then in the Mellin variable, allow us to retain the first order of
vanishing even at a collision. -/
noncomputable section
namespace Cue.CrossParam
open Filter Metric EdgeFactors EdgeResidue PrincipalPart CrossCircle
open scoped Topology

variable {k p w : ℂ} {r R B : ℝ} {j n : ℕ} {i : Bool} {f : Face}

def M (i : Bool) (f : Face) (n : ℕ) (z w : ℂ) := numerator i n z w / tailProd f n z w

theorem lipschitz {F : ℂ → ℂ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ F (closedBall k r))
    (hh : ∀ z ∈ closedBall k r, ‖F z‖ ≤ B) {z : ℂ} (hz : z ∈ closedBall k r) (hn : z ≠ k) :
    ‖(F z - F k)/(z-k)‖ ≤ (B+B)/r := by
  let G (w : ℂ) := (F w-F k)/(w-k)
  have hg : Regular k G := by
    refine ⟨dslope F k,SeriesStrip.next (ha k (mem_closedBall_self hr.le)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h := sub_smul_dslope F k w
    rw [smul_eq_mul] at h
    exact (div_eq_iff (sub_ne_zero.mpr hw)).mpr (h.symm.trans (mul_comm _ _))
  refine maximum (F := G) hr hg ?_ ?_ hz hn
  · intro x hx hx'
    exact ((ha _ hx).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hx')
  · intro x hx
    unfold G
    rw [norm_div,← dist_eq_norm x k,mem_sphere.mp hx]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hh x (sphere_subset_closedBall hx)) (hh k (mem_closedBall_self hr.le)))) hr.le

theorem diff_tail (f : Face) (n : ℕ) (w : ℂ) :
    Differentiable ℂ (fun z => tailProd f n z w) := by
  have hc : Differentiable ℂ (fun z => CommonDen.denom (EdgeData.ind z) n w) := by
    unfold CommonDen.denom
    induction n with
    | zero => simp [differentiable_const]
    | succ n ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (by unfold EdgeData.ind EdgeData.c; fun_prop)
  apply Differentiable.mul _ hc
  cases f <;> simp only [rest,left,right,EdgeData.c,Cone.w₂,Cone.w₃,Cone.w₄] <;> fun_prop

theorem uniform (i : Bool) (hk : -1 < k.re) (hr : 0 < R) (hr' : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] k, ∀ w ∈ sphere (-(j:ℂ)) R,
      ‖(M i f (j+1) z w - M i f (j+1) k w)/(z-k)‖ ≤ B := by
  obtain ⟨U,A,hU,hu,hk',hu'⟩ := SeriesBound.bound i hk (SeriesMatch.one j)
  have ne {w : ℂ} (hw : w ∈ sphere (-(j:ℂ)) R) : w ≠ -↑j :=
    dist_pos.mp (show 0 < dist w (-↑j) by rwa [mem_sphere.mp hw])
  obtain ⟨D,hD⟩ := inverse f (j+1) (p := -↑j) (R := R) (k := k)
    (fun w hw => hd.self_of_nhds w (sphere_subset_closedBall hw) (ne hw))
  obtain ⟨r,hr₁,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr (hU.mem_nhds hu)).and (hd.and hD))
  refine ⟨(A*D+A*D)/r,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds k hr₁)]
    with z hz hz' w hw
  have hw' := sphere_subset_closedBall hw
  have hm := closedBall_subset_closedBall hr' hw'
  refine lipschitz (F := fun x => M i f (j+1) x w) hr₁ ?_ ?_ hz' hz
  · intro x hx
    obtain ⟨h,h',_⟩ := hs hx
    exact (SeriesBound.hol i (hk' x h) (CrossCompare.half hm)).div
      ((diff_tail f (j+1) w).analyticAt x) (h' _ hw' (ne hw))
  · intro x hx
    obtain ⟨h,_,h'⟩ := hs hx
    change ‖M i f (j+1) x w‖ ≤ _
    rw [M,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hu' x h w hm) (h' _ hw) (norm_nonneg _) ((norm_nonneg _).trans (hu' x h w hm))

end Cue.CrossParam
