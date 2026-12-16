import Cue.LastZeroDisk

/-! # The first-order boundary estimate on the adjusted germ -/
noncomputable section
namespace Cue.LastZeroBound
open Filter Metric PrincipalPart EdgeFactors EdgeResidue CrossParam
open Cone (w₃ w₄)
open CrossCompare ResidueParameter EdgeMellin LimitFill Endpoint LastZeroDisk
open scoped Topology

variable {z r w : ℂ} {R C D : ℝ}

theorem boundary (hz : z ∈ domain) (hr : 0 < R) (hs : R ≤ 1/2)
    (hu : dist (v z) p < R/2) (hx : dist (w₄ z) p < R/2)
    (hd : ∀ w ∈ closedBall p R, w ≠ p → w ≠ v z → tailProd .triple 10 z w ≠ 0)
    (hw : w ∈ sphere p R)
    (hc : ‖M true .triple 10 z w - L true w‖ ≤ C*‖z‖)
    (hd' : ‖M false .triple 10 z w - L false w‖ ≤ D*‖z‖) :
    ‖fill (LastDisk.adjusted 9 E z (v z) r) w - (L true w + L false w)‖ ≤
      (C+D)*‖z‖ + 4*‖r‖ := by
  have h₁ : w ≠ p := dist_pos.mp (by rwa [mem_sphere.mp hw])
  have h₂ : w ≠ v z := dist_pos.mp ((half_pos hr).trans (radius hr hu hw))
  have h₃ := sphere_subset_closedBall hw
  have h₄ : AnalyticAt ℂ (LastDisk.adjusted 9 E z (v z) r) w :=
    LastDisk.off hz h₂ analyticAt_const (half (closedBall_subset_closedBall hs h₃))
      (hd _ h₃ h₁ h₂)
  have he : Q .triple 10 E z w = M true .triple 10 z w + M false .triple 10 z w := by
    simp [Q,E,M,add_div]
  rw [equal h₄,LastDisk.adjusted,he,
    show ∀ a b c d e : ℂ, a+b-c-(d+e) = (a-d)+(b-e)-c by intros;ring,
    add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hc hd')) (term hr hu hx hw))

theorem compare (hz : z ∈ domain) (hr : 0 < R) (hs : R ≤ 1/2)
    (hu : dist (v z) p < R/2) (hx : dist (w₄ z) p < R/2)
    (hn : v z ≠ p) (hn' : w₄ z ≠ v z)
    (hd : ∀ w ∈ closedBall p R, w ≠ p → w ≠ v z → tailProd .triple 10 z w ≠ 0)
    (hh : Regular (v z) (fun w => transform true z w - E w * transform false z w - r/(w-v z)))
    (ha : ∀ i, AnalyticOnNhd ℂ (L i) (closedBall p R))
    (hc : ∀ w ∈ sphere p R, ‖M true .triple 10 z w - L true w‖ ≤ C*‖z‖)
    (hd' : ∀ w ∈ sphere p R, ‖M false .triple 10 z w - L false w‖ ≤ D*‖z‖) :
    ‖S z - (L true (w₄ z) + L false (w₄ z))‖ ≤ (C+D)*‖z‖ + 4*‖r‖ := by
  have hw : w₄ z ∈ closedBall p R := mem_closedBall.mpr (by linarith)
  have hF : AnalyticOnNhd ℂ (fill (LastDisk.adjusted 9 E z (v z) r)) (closedBall p R) :=
    LastDisk.disk hz hr hs (show dist (v z) p < R by linarith) hn
      (fun _ _ => analyticAt_const) (by norm_num [E]) hd hh
  have hs' : fill (LastDisk.adjusted 9 E z (v z) r) (w₄ z) = S z := by
    rw [LastDisk.at_root hz hn' (show AnalyticAt ℂ E (w₄ z) from analyticAt_const)
      (half (closedBall_subset_closedBall hs hw))]
    simp [CrossMoving.defect,E,S]
  rw [← hs']
  exact LastDisk.maximum (F := fun w =>
    fill (LastDisk.adjusted 9 E z (v z) r) w - (L true w + L false w)) hr
    (fun w h => (hF w h).sub ((ha true w h).add (ha false w h)))
    (fun w h => boundary hz hr hs hu hx hd h (hc w h) (hd' w h)) hw

end Cue.LastZeroBound
