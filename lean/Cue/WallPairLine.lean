import Cue.WallCayley
import Cue.PairSmooth

/-! # Two affine substitutions in the physical pair integral
First take the signed half gap t, then introduce the shifted coordinate z.
The absolute Jacobians 2 and 1/2 cancel exactly. -/
noncomputable section
namespace Cue.WallPairLine
open MeasureTheory Set Filter PairChart PairSmooth

theorem affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c d : ℝ) (hd : d ≠ 0) :
    (Integrable f ↔ Integrable (fun x => |d| • f (c+d*x))) ∧
    (∫ x, f x) = ∫ x : ℝ, |d| • f (c+d*x) := by
  let g (x : ℝ) := c+d*x
  have hg (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : HasDerivWithinAt g d univ x := by
    have he := ((hasDerivAt_id' x).const_mul d).const_add c
    simpa [g] using he.hasDerivWithinAt (s := univ)
  have hin : InjOn g univ := fun _ _ _ _ he => mul_left_cancel₀ hd (add_left_cancel he)
  have hon : g '' univ = univ := by
    ext y
    exact ⟨fun _ => trivial,fun _ => ⟨(y-c)/d,trivial, by unfold g;field_simp;ring⟩⟩
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (f' := fun _ => d) hg hin f
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun _ => d) hg hin f
  rw [hon,integrableOn_univ,integrableOn_univ] at hi
  rw [hon,Measure.restrict_univ] at he
  exact ⟨hi,he⟩

def branch (f : ℝ × ℝ → ℂ) (γ t z : ℝ) :=
  let a := center γ z (q t)
  f (a+t,a-t)

theorem line (γ : ℝ) {f : ℝ × ℝ → ℂ} (hm : Measurable f) (hi : Integrable f) :
    Integrable (fun t => ∫ z, branch f γ t z) ∧
    (∀ᵐ t, Integrable (branch f γ t)) ∧
    (∫ p, f p) = ∫ t, ∫ z, branch f γ t z := by
  let g := fun p : ℝ × ℝ => |(-2 : ℝ)| • f (p.1,p.1+(-2)*p.2)
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  have hg : Integrable g (volume.prod volume) := by
    have hgm : Measurable g := by
      exact (hm.comp (show Measurable
        (fun p : ℝ × ℝ => (p.1,p.1+(-2)*p.2)) by fun_prop)).const_smul |(-2:ℝ)|
    apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi.prod_right_ae] with x hx
      exact (affine (fun y => f (x,y)) x (-2) (by norm_num)).1.mp hx
    · refine hi.integral_norm_prod_left.congr (Eventually.of_forall ?_)
      intro x
      simp only [g,norm_smul,Real.norm_eq_abs,abs_abs,← smul_eq_mul]
      exact (affine (fun y => ‖f (x,y)‖) x (-2) (by norm_num)).2
  let c (t : ℝ) := center γ 0 (q t) + t
  have change (t : ℝ) :
      (fun z => |(-1/2 : ℝ)| • g (c t + (-1/2)*z,t)) = branch f γ t := by
    funext z
    unfold g branch
    dsimp only
    rw [smul_smul, show |(-1/2:ℝ)| * |-2| = 1 by norm_num,one_smul]
    congr 2 <;> unfold c PairSmooth.center <;> ring
  have e (t : ℝ) : (∫ x, g (x,t)) = ∫ z, branch f γ t z := by
    rw [← change t]
    exact (affine (fun x => g (x,t)) (c t) (-1/2) (by norm_num)).2
  refine ⟨hg.integral_prod_right.congr (Eventually.of_forall e),?_,?_⟩
  · filter_upwards [hg.prod_left_ae] with t ht
    rw [← change t]
    exact (affine (fun x => g (x,t)) (c t) (-1/2) (by norm_num)).1.mp ht
  · calc
      _ = ∫ p, g p ∂volume.prod volume := by
        rw [integral_prod f hi, integral_prod g hg]
        exact integral_congr_ae (Eventually.of_forall (fun x =>
          (affine (fun y => f (x,y)) x (-2) (by norm_num)).2))
      _ = _ := by
        rw [integral_prod_symm g hg]
        exact integral_congr_ae (Eventually.of_forall e)

end Cue.WallPairLine
