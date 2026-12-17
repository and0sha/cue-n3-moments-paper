import Cue.AngleSmooth
import Cue.Angular

/-! # The cubic on a smooth radial path and its angular gradients -/
noncomputable section
namespace Cue.AngleCubic
open ZeroLocus Torus Complex AngleSmooth
open scoped Topology ContDiff Real ComplexConjugate

def X (j : Fin 3) (p : Point) := root j (0,p.2)
def rad (R : ℝ → ℝ) (p : Point) : ℂ := R p.1
def P (R : ℝ → ℝ) (p : Point) :=
  AngleRank.cubic (rad R p) (X 0 p) (X 1 p) (X 2 p)
def mass (p : Point) := ((‖Δ (0,p.2)‖^2 : ℝ) : ℂ)

variable {R : ℝ → ℝ} {F G : Weight} {p : Point}

theorem unit (j : Fin 3) (p : Point) : X j p * conj (X j p) = 1 := by
  fin_cases j <;> simp [X,root,x₁,x₂,x₃,x_conj]

theorem root_nice (j : Fin 3) : Nice (X j) := by
  constructor
  · have h : ContDiff ℝ ∞ (fun p : Point => ((0:ℝ),p.2)) :=
      contDiff_const.prodMk contDiff_snd
    fin_cases j
    · exact smooth_x₁.comp h
    · exact smooth_x₂.comp h
    · exact smooth_x₃.comp h
  · intro i q
    fin_cases j <;> fin_cases i <;>
      simp [X,root,x₁,x₂,x₃,step,angular,Prod.smul_mk,x_periodic]

theorem mass_nice : Nice mass := by
  let D (p : Point) := (X 0 p-X 1 p)*(X 0 p-X 2 p)*(X 1 p-X 2 p)
  have hd : Nice D := ((root_nice 0).sub (root_nice 1) |>.mul
    ((root_nice 0).sub (root_nice 2))).mul ((root_nice 1).sub (root_nice 2))
  have he : mass = fun p => D p * conj (D p) := by
    funext q
    rw [Complex.mul_conj,← Complex.sq_norm]
    rfl
  rw [he]
  exact hd.mul hd.star

theorem rad_nice (h : Path R) : Nice (rad R) := by
  refine ⟨ofRealCLM.contDiff.comp (h.smooth.comp contDiff_fst),?_⟩
  intro i q
  fin_cases i <;> simp [rad,step,angular,Prod.smul_mk]

theorem nice (h : Path R) : Nice (P R) := by
  have r := rad_nice h
  have a := root_nice 0
  have b := root_nice 1
  have c := root_nice 2
  unfold P AngleRank.cubic
  simp only [pow_two]
  exact (((const 3).mul (r.mul r)).sub (((const 2).mul r).mul ((a.add b).add c))).add
    (((a.mul b).add (a.mul c)).add (b.mul c))

theorem physical (R : ℝ → ℝ) (q : Point) :
    P R q = deriv (Physical.cubic q.2) (R q.1) := by
  rw [(Physical.cubic_deriv _ _).deriv]
  rfl

theorem ang_root (i j : Fin 3) (q : Point) :
    dAngle i (X j) q = if i=j then X j q * I else 0 := by
  have hr : DifferentiableAt ℝ (root j) ((0:ℝ),q.2) := by
    fin_cases j
    · exact smooth_x₁ (n := 1) |>.differentiable_one _
    · exact smooth_x₂ (n := 1) |>.differentiable_one _
    · exact smooth_x₃ (n := 1) |>.differentiable_one _
  have ht := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) q).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) q).snd
  have he := (hr.hasFDerivAt.comp q ht).fderiv
  simp only [id_eq] at he
  change dAngle i (root j ∘ (fun y : Point => ((0:ℝ),y.2))) q = _
  rw [dAngle,he,ContinuousLinearMap.comp_apply]
  have h₀ : ((0 : Point →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ Angles).comp
      (ContinuousLinearMap.id ℝ Point))) (angular i) = angular i := by
    fin_cases i <;> rfl
  rw [h₀]
  exact Angular.angle_roots i j _

theorem ang_rad (h : Path R) (i : Fin 3) (q : Point) : dAngle i (rad R) q = 0 := by
  have h₁ := (ofRealCLM.hasFDerivAt.comp q.1
    (h.smooth.differentiable (by simp) q.1).hasFDerivAt).comp q (hasFDerivAt_id (𝕜 := ℝ) q).fst
  have hz : (angular i).1 = 0 := by fin_cases i <;> rfl
  change dAngle i ((ofRealCLM ∘ R) ∘ fun y : Point => y.1) q = _
  rw [dAngle,h₁.fderiv,ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    show (ContinuousLinearMap.fst ℝ ℝ Angles) (angular i) = 0 from hz,map_zero]

theorem ang_star (h : Nice F) (i : Fin 3) (q : Point) :
    dAngle i (fun y => conj (F y)) q = conj (dAngle i F q) := by
  change dAngle i (conjCLE.toContinuousLinearMap ∘ F) q = _
  rw [dAngle,(conjCLE.toContinuousLinearMap.hasFDerivAt.comp q
    (h.diff q).hasFDerivAt).fderiv]
  rfl

theorem ang_mul (i : Fin 3) (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G p) :
    dAngle i (fun q => F q * G q) p = dAngle i F p * G p + F p * dAngle i G p := by
  change dAngle i (F*G) p = _
  simp only [dAngle,fderiv_mul hf hg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem ang_add (i : Fin 3) (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G p) :
    dAngle i (fun q => F q + G q) p = dAngle i F p + dAngle i G p := by
  change dAngle i (F+G) p = _
  simp only [dAngle,fderiv_add hf hg,ContinuousLinearMap.add_apply]

theorem ang_sub (i : Fin 3) (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G p) :
    dAngle i (fun q => F q - G q) p = dAngle i F p - dAngle i G p := by
  change dAngle i (F-G) p = _
  simp only [dAngle,fderiv_sub hf hg,ContinuousLinearMap.sub_apply]

theorem ang_const (i : Fin 3) (z : ℂ) (q : Point) :
    dAngle i (fun _ => z) q = 0 := by
  change dAngle i (Function.const _ z) q = _
  simp [dAngle]

set_option maxHeartbeats 800000 in
theorem grad (h : Path R) (q : Point) :
    dAngle 0 (P R) q = I * AngleRank.A (rad R q) (X 0 q) (X 1 q) (X 2 q) ∧
    dAngle 1 (P R) q = I * AngleRank.A (rad R q) (X 1 q) (X 0 q) (X 2 q) ∧
    dAngle 2 (P R) q = I * AngleRank.A (rad R q) (X 2 q) (X 0 q) (X 1 q) := by
  have hx (i : Fin 3) := (root_nice i).diff q
  have hr := (rad_nice h).diff q
  have he (i : Fin 3) :
      dAngle i (P R) q =
      -(2*rad R q)*(dAngle i (X 0) q+dAngle i (X 1) q+dAngle i (X 2) q)
        + (dAngle i (X 0) q*X 1 q+X 0 q*dAngle i (X 1) q)
        + (dAngle i (X 0) q*X 2 q+X 0 q*dAngle i (X 2) q)
        + (dAngle i (X 1) q*X 2 q+X 1 q*dAngle i (X 2) q) := by
    unfold P AngleRank.cubic
    simp (disch := first | exact hr | apply hx | fun_prop) only [pow_two,
      ang_add,ang_sub,ang_mul,ang_const,ang_rad h]
    ring
  simp only [he,ang_root,AngleRank.A]
  simp (config := { decide := true })
  constructor
  · ring
  constructor <;> ring

theorem det_I (a b : ℂ) : AngleRank.det (I*a) (I*b) = AngleRank.det a b := by
  simp only [AngleRank.det,map_mul,conj_I]
  linear_combination -(a*conj b-b*conj a)*I_sq

theorem transverse (h : Path R) (p : Point) (hp : P R p = 0)
    (hm : ∀ i j, AngleRank.det (dAngle i (P R) p) (dAngle j (P R) p) = 0) : False := by
  have hr := h.safe p.1
  have hr₁ : rad R p ^ 2 ≠ 1 := by unfold rad; exact_mod_cast hr.1.ne
  have hr₃ : 9*rad R p ^ 2 ≠ 1 := by unfold rad; exact_mod_cast hr.2
  obtain ⟨e,f,g⟩ := grad h p
  apply AngleRank.rank (by simp [rad]) hr₁ hr₃ (unit 0 p) (unit 1 p) (unit 2 p) hp
  · simpa only [e,f,det_I] using hm 0 1
  · simpa only [e,g,det_I] using hm 0 2
  · simpa only [f,g,det_I] using hm 1 2

end Cue.AngleCubic
