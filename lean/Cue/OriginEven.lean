import Cue.InteriorEquation

/-! # The signed-radius moment is even

Translate the three angles simultaneously. The derivative of this
integral is the integral of an angular divergence. A translation by π
sends the signed radius to its opposite. -/
noncomputable section
namespace Cue.OriginEven
open Complex Filter Set ZeroLocus Torus AngleSmooth AngleCubic AngleShift
open AnglePhysical AngleEntire
open scoped Real ContDiff Topology

def spin : Point →L[ℝ] Point :=
  let t := ContinuousLinearMap.fst ℝ ℝ Angles
  let a := ContinuousLinearMap.snd ℝ ℝ Angles
  let x := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp a
  let yz := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp a
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  (0 : Point →L[ℝ] ℝ).prod ((x+t).prod ((y+t).prod (z+t)))

theorem spin_apply (p : Point) : spin p = (0,p.2.1+p.1,p.2.2.1+p.1,p.2.2.2+p.1) := rfl

theorem spin_dir (m : Fin 3) : spin (angular m) = angular m := by
  fin_cases m <;> norm_num [spin_apply,angular]

theorem invariant {F : Weight} (h : ContDiff ℝ 1 F)
    (hp : ∀ i, Function.Periodic F (step i)) (t : ℝ) :
    integrate (F ∘ spin) t = integrate (F ∘ spin) 0 := by
  have hd : ContDiff ℝ 1 (F ∘ spin) := h.comp spin.contDiff
  have he : dt (F ∘ spin) = fun p => ∑ i, dAngle i (F ∘ spin) p := by
    funext p
    simp only [dt,dAngle,(h.differentiable_one (spin p) |>.hasFDerivAt.comp p
      spin.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,spin_dir,Fin.sum_univ_three]
    rw [show spin (1,0) = angular 0+angular 1+angular 2 by
      norm_num [spin_apply,angular,Prod.mk_add_mk],map_add,map_add]
  have hq (i : Fin 3) : Function.Periodic (F ∘ spin) (step i) := by
    intro p
    simp only [Function.comp_apply,map_add,step,map_smul,spin_dir]
    exact hp i (spin p)
  have hz (u : ℝ) : HasDerivAt (integrate (F ∘ spin)) 0 u := by
    have hh : integrate (dt (F ∘ spin)) u = 0 := by
      rw [he,integrate,MeasureTheory.integral_finset_sum _ (fun i _ =>
        angular_integrable cube_compact (dAngle_continuous hd i) u)]
      exact Finset.sum_eq_zero fun i _ => periodic_cancellation hd i u (boundary i (hq i) u)
    rw [← hh]
    exact hasDerivAt_integral cube_compact hd u
  exact is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv) t 0

theorem half (a : ℝ) : x 0 (a+π) = -(x 0 a) := by
  simp [x,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]

theorem reflect (r : ℝ) (a : Angles) : P (fun _ => r) (spin (π,a)) = P (fun _ => -r) (0,a) := by
  simp only [P,rad,spin_apply,AngleRank.cubic,X,root,x₁,x₂,x₃,half,ofReal_neg]
  ring

theorem mass_eq (a : Angles) : mass (spin (π,a)) = mass (0,a) := by
  have he : Δ (0,(spin (π,a)).2) = -(Δ (0,a)) := by
    simp only [spin_apply,Δ,x₁,x₂,x₃,half]
    ring
  rw [mass,mass,he,norm_neg]

theorem initial {r : ℝ} (hr : Safe r) {k : ℂ} (hk : 1 < k.re) :
    moment (fun _ => -r) mass k 0 = moment (fun _ => r) mass k 0 := by
  let R := fun _ : ℝ => r
  let F (p : Point) := AnglePower.K R k p * mass p
  have hs := AnglePower.smooth (k := k) (m := 1) (constant hr) (by norm_num;linarith)
  have hc : ContDiff ℝ 1 F := hs.mul mass_nice.one
  have hi := invariant hc (fun i => (AnglePower.per (constant hr) k i).mul (mass_nice.per i)) π
  have h₀ (a : Angles) : spin (0,a) = (0,a) := by simp [spin_apply]
  simp only [integrate,Function.comp_apply,F,R,h₀,AnglePower.value,reflect,mass_eq] at hi
  simpa only [moment,pair,integrate,AnglePower.value] using hi

theorem even {r : ℝ} (hr : Safe r) (k : ℂ) : ray k (-r) = ray k r := by
  have hn : Safe (-r) := by simpa only [Safe,neg_sq] using hr
  have h (u : ℝ) (hu : Safe u) : AnalyticOnNhd ℂ (fun z => ray z u) univ :=
    fun z _ => analyticAt_const.mul ((hol (constant hu) mass_nice 0).analyticAt z)
  apply (h _ hn).eqOn_of_preconnected_of_eventuallyEq (h _ hr)
    isPreconnected_univ (mem_univ (2:ℂ)) _ (mem_univ k)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2:ℂ).re by norm_num)] with z hz
  have hp : 0 < z.re := lt_trans zero_lt_one hz
  rw [ray,ray,positive (constant hn) mass_nice hp,positive (constant hr) mass_nice hp,initial hr hz]

theorem safe : Safe 0 := by norm_num [Safe]

theorem odd (k : ℂ) {n : ℕ} (hn : Odd n) : iteratedDeriv n (ray k) 0 = 0 := by
  have he : (fun r => ray k (-r)) =ᶠ[𝓝 0] ray k := by
    filter_upwards [AngleSmooth.opened.mem_nhds safe] with r hr using even hr k
  have hh := he.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg,hn.neg_one_pow,neg_zero,neg_smul,one_smul] at hh
  exact neg_eq_self.mp hh

end Cue.OriginEven
