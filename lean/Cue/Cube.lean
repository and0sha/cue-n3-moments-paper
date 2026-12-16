import Cue.TorusIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular cancellation on the full three-torus

Fubini reduces the integral of an angular derivative on the cube to one
periodic section at a time. For the contraction with the certificate
vector field all three choices of direction and every monomial degree
are covered. The simultaneous angular rotation is treated by summing the
three components. This removes the velocity term after integration.
-/

noncomputable section
namespace Cue.Torus
open ZeroLocus MeasureTheory Set
open scoped Real

private def arc : Set ℝ := Icc 0 (2 * π)

private theorem cube_eq : cube = arc ×ˢ (arc ×ˢ arc) := by
  unfold cube arc
  rw [Icc_prod_Icc, Icc_prod_Icc]
  rfl

private theorem section_zero {G : ℝ × ℝ → ℂ} (hG : Continuous G)
    (hz : ∀ x, (∫ y in arc, G (x, y)) = 0) :
    (∫ p in arc ×ˢ arc, G p) = 0 := by
  have hi : IntegrableOn G (arc ×ˢ arc) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hG.continuousOn
  change (∫ p in arc ×ˢ arc, G p ∂volume.prod volume) = 0
  rw [setIntegral_prod G hi]
  simp only [hz, integral_zero]

private theorem section_zero_swap {G : ℝ × ℝ → ℂ} (hG : Continuous G)
    (hz : ∀ y, (∫ x in arc, G (x, y)) = 0) :
    (∫ p in arc ×ˢ arc, G p) = 0 := by
  have hi : IntegrableOn G (arc ×ˢ arc) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hG.continuousOn
  change (∫ p in arc ×ˢ arc, G p ∂volume.prod volume) = 0
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm G hi]
  simp only [hz, integral_zero]

private theorem cube_zero {G : Point → ℂ} (hG : Continuous G) (m : Fin 3) (t : ℝ)
    (hz : ∀ a b, (∫ θ in arc, G (circle m t a b θ)) = 0) :
    integrate G t = 0 := by
  let f : Angles → ℂ := fun a => G (t,a)
  have hi : IntegrableOn f (arc ×ˢ (arc ×ˢ arc)) (volume.prod volume) := by
    rw [← cube_eq]
    exact angular_integrable cube_compact hG t
  rw [integrate, cube_eq]
  change (∫ p in arc ×ˢ (arc ×ˢ arc), f p ∂volume.prod volume) = 0
  have hc (x : ℝ) : Continuous (fun q : ℝ × ℝ => f (x,q)) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  fin_cases m
  · unfold IntegrableOn at hi
    rw [← Measure.prod_restrict] at hi ⊢
    rw [integral_prod_symm f hi]
    have h (p : ℝ × ℝ) : (∫ x in arc, f (x,p)) = 0 := hz p.1 p.2
    simp only [h, integral_zero]
  · rw [setIntegral_prod f hi]
    have h (x : ℝ) : (∫ p in arc ×ˢ arc, f (x,p)) = 0 :=
      section_zero_swap (hc x) (fun z => hz x z)
    simp only [h, integral_zero]
  · rw [setIntegral_prod f hi]
    have h (x : ℝ) : (∫ p in arc ×ˢ arc, f (x,p)) = 0 :=
      section_zero (hc x) (fun y => hz x y)
    simp only [h, integral_zero]

/-- Coordinate directions, the first coordinate (log u) held fixed. -/
def angular (m : Fin 3) : Point :=
  match m.val with
  | 0 => (0,1,0,0)
  | 1 => (0,0,1,0)
  | _ => (0,0,0,1)

def dAngle (m : Fin 3) (F : Point → ℂ) (p : Point) :=
  fderiv ℝ F p (angular m)

private theorem circle_deriv (m : Fin 3) (t a b θ : ℝ) :
    HasDerivAt (circle m t a b) (angular m) θ := by
  have i := hasDerivAt_id' θ
  have c (r : ℝ) := hasDerivAt_const θ r
  fin_cases m
  · exact (c t).prodMk (i.prodMk ((c a).prodMk (c b)))
  · exact (c t).prodMk ((c a).prodMk (i.prodMk (c b)))
  · exact (c t).prodMk ((c a).prodMk ((c b).prodMk i))

theorem dAngle_continuous {F : Point → ℂ} (hF : ContDiff ℝ 1 F) (m : Fin 3) :
    Continuous (dAngle m F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem dAngle_circle {F : Point → ℂ} (hF : ContDiff ℝ 1 F) (m : Fin 3) (t a b : ℝ) :
    (fun θ => dAngle m F (circle m t a b θ)) = deriv (F ∘ circle m t a b) := by
  funext θ
  exact ((hF.differentiable_one _).hasFDerivAt.comp_hasDerivAt θ
    (circle_deriv m t a b θ)).deriv.symm

/-- A periodic primitive suffices. No assumption on its zero set is needed. -/
theorem periodic_cancellation {F : Point → ℂ} (hF : ContDiff ℝ 1 F) (m : Fin 3)
    (t : ℝ) (hp : ∀ a b, F (circle m t a b (2*π)) = F (circle m t a b 0)) :
    integrate (dAngle m F) t = 0 := by
  apply cube_zero (dAngle_continuous hF m) m
  intro a b
  have h := hF.comp (smooth_circle m t a b)
  rw [arc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity),
    dAngle_circle hF, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => h.differentiable_one x) ((h.continuous_deriv le_rfl).intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (hp a b)

variable {k : ℂ} {j : ℕ}

private theorem jet_C1 (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6) :
    ContDiff ℝ 1 (jet k j q) := by
  apply (jet_contDiff hk (show j ≤ 6 by omega) q).of_le
  exact_mod_cast (show 1 ≤ 6 - j by omega)

/-- The coordinate root selected by the angular index. -/
def root (m : Fin 3) : Point → ℂ :=
  match m.val with
  | 0 => x₁
  | 1 => x₂
  | _ => x₃

/-- The coefficient of the contraction on the cube.
Degrees 0, 1 and 2 correspond to the three vector fields in the paper. -/
def field (k : ℂ) (j : ℕ) (q : Ring6) (d : ℕ) (m : Fin 3) (p : Point) :=
  jet k j q p * (root m p)^d / root m p

theorem field_contDiff (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6) (d : ℕ) (m : Fin 3) :
    ContDiff ℝ 1 (field k j q d m) := by
  have hx : ContDiff ℝ 1 (root m) := by
    fin_cases m
    · exact smooth_x₁
    · exact smooth_x₂
    · exact smooth_x₃
  have hn : ∀ p, root m p ≠ 0 := by
    intro p
    fin_cases m <;> exact x_ne _ _
  unfold field
  simp only [div_eq_mul_inv]
  exact ((jet_C1 hk hj q).mul (hx.pow d)).mul (hx.inv hn)

/-- Every coordinate flux integrates to zero on the same full cube. -/
theorem field_cancellation (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6)
    (d : ℕ) (m : Fin 3) (t : ℝ) :
    integrate (dAngle m (field k j q d m)) t = 0 := by
  have hF := field_contDiff hk hj q d m
  apply cube_zero (dAngle_continuous hF m) m
  intro a b
  have h : field k j q d m ∘ circle m t a b = flux k j q d m t a b := by
    fin_cases m <;> rfl
  rw [arc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity), dAngle_circle hF, h]
  simpa only [zero_add] using angular_exact hk hj q d m t a b 0

theorem flux_sum_cancellation (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6)
    (d : ℕ) (t : ℝ) :
    integrate (fun p => ∑ m : Fin 3, dAngle m (field k j q d m) p) t = 0 := by
  simp only [integrate]
  rw [integral_finset_sum _ (fun m _ => angular_integrable cube_compact
    (dAngle_continuous (field_contDiff hk hj q d m) m) t)]
  exact Finset.sum_eq_zero fun m _ => field_cancellation hk hj q d m t

/-- Simultaneous rotation of the three angles. -/
def rotation (F : Point → ℂ) (p : Point) :=
  fderiv ℝ F p (0,1,1,1)

theorem rotation_cancellation (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6) (t : ℝ) :
    integrate (rotation (jet k j q)) t = 0 := by
  have hF := jet_C1 hk hj q
  have h : rotation (jet k j q) =
      fun p => ∑ m : Fin 3, dAngle m (jet k j q) p := by
    funext p
    rw [rotation, show ((0,1,1,1) : Point) = angular 0 + angular 1 + angular 2 by
      norm_num [angular, Prod.mk_add_mk], map_add, map_add, Fin.sum_univ_three]
    rfl
  rw [h, integrate, integral_finset_sum _ (fun m _ =>
    angular_integrable cube_compact (dAngle_continuous hF m) t)]
  refine Finset.sum_eq_zero (fun m _ => periodic_cancellation hF m t ?_)
  intro a b
  simpa only [zero_add] using jet_periodic k j q m t a b 0

/-- The Euler derivative corrected for the radial motion. -/
def fixed (F : Point → ℂ) (p : Point) :=
  dt F p + Complex.I / 2 * rotation F p

/-- The motion correction integrates to zero, even on tori that meet A=0. -/
theorem jet_fixed_derivative (hk : 3 < k.re) (hj : j ≤ 5) (q : Ring6) (t : ℝ) :
    HasDerivAt (integrate (jet k j q)) (integrate (fixed (jet k j q)) t) t := by
  have hd := (jet_C1 hk hj q).continuous_fderiv one_ne_zero
  have h₁ : Continuous (dt (jet k j q)) := hd.clm_apply continuous_const
  have h₂ : Continuous (rotation (jet k j q)) := hd.clm_apply continuous_const
  have h : integrate (fixed (jet k j q)) t = integrate (dt (jet k j q)) t := by
    unfold integrate fixed
    rw [integral_add (angular_integrable cube_compact h₁ t)
      ((angular_integrable cube_compact h₂ t).const_mul (Complex.I/2)), integral_const_mul]
    rw [show (∫ a in cube, rotation (jet k j q) (t,a)) = 0 from
      rotation_cancellation hk hj q t, mul_zero, add_zero]
  rw [h]
  exact jet_integral_derivative hk hj q t

end Cue.Torus
