import Cue.LastCenter
import Cue.LastDisk

/-! # Comparison with the central Mellin disk at k = 0
We use the sum of the two germs to cancel the ordinary pole at −9.
The nearby translate of the radial pole has to be removed separately. -/
noncomputable section
namespace Cue.LastZeroDisk
open Filter Metric PrincipalPart EdgeFactors EdgeResidue Cone CrossParam
open CrossCompare ResidueParameter EdgeMellin LimitFill Endpoint
open scoped Topology

def p := -(↑(9:ℕ):ℂ)
def v (z : ℂ) := w₃ z - 4
def E (_ : ℂ) := (-1 : ℂ)
def L (i : Bool) := fill (M i .triple 10 0)
def S (z : ℂ) := amplitude true .triple z + amplitude false .triple z

variable {z r w : ℂ} {R C D : ℝ}

theorem one : LastRows.One 0 v := by
  constructor
  · intro m hm
    have h := congrArg Complex.re hm
    norm_num [w₄,w₂] at h
    have h' : 2*(m:ℝ) = 13 := by linarith
    have h'' : 2*m = 13 := by exact_mod_cast h'
    omega
  · intro m hm z
    have h := congrArg Complex.re hm
    norm_num [w₄,w₃] at h
    have h' : (m:ℝ) = 4 := by linarith
    have h'' : m = 4 := by exact_mod_cast h'
    simp [v,h'']

theorem near (hr : 0 < R) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), dist (v z) p < R/2 ∧ dist (w₄ z) p < R/2 ∧
      v z ≠ p ∧ w₄ z ≠ v z := by
  have hv : Tendsto v (𝓝 0) (𝓝 p) := by
    simpa only [show v 0 = p by norm_num [v,w₃,p]] using
      (show Continuous v by unfold v w₃;fun_prop).tendsto 0
  have hw : Tendsto w₄ (𝓝 0) (𝓝 p) := by
    simpa only [show w₄ 0 = p by norm_num [w₄,p]] using
      (show Continuous w₄ by unfold w₄;fun_prop).tendsto 0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hv.eventually (ball_mem_nhds _ (half_pos hr))),mem_nhdsWithin_of_mem_nhds
    (hw.eventually (ball_mem_nhds _ (half_pos hr)))] with z hz h₁ h₂
  change z ≠ 0 at hz
  refine ⟨h₁,h₂,fun h => hz ?_,fun h => hz ?_⟩
  · norm_num [v,w₃,p] at h
    linear_combination -h/3
  · unfold w₄ v w₃ at h
    linear_combination -h

theorem radius (_hr : 0 < R) (hu : dist (v z) p < R/2) (hw : w ∈ sphere p R) :
    R/2 < dist w (v z) := by
  linarith [dist_triangle w (v z) p,mem_sphere.mp hw]

theorem term (hr : 0 < R) (hu : dist (v z) p < R/2) (hx : dist (w₄ z) p < R/2)
    (hw : w ∈ sphere p R) : ‖(w-w₄ z)*(r/(w-v z))‖ ≤ 4*‖r‖ := by
  have h₁ := radius hr hu hw
  have h₂ : dist w (w₄ z) ≤ 4*dist w (v z) := by
    linarith [dist_triangle w p (w₄ z),dist_comm p (w₄ z),mem_sphere.mp hw]
  rw [norm_mul,norm_div,← dist_eq_norm,← dist_eq_norm,← mul_div_assoc,
    div_le_iff₀ (by linarith)]
  calc
    _ ≤ (4 * dist w (v z))*‖r‖ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    _ = _ := by ring

end Cue.LastZeroDisk
