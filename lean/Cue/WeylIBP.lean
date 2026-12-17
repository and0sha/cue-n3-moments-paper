import Cue.WeylDrift

/-! # Recursion on the torus with and without the Weyl density -/
noncomputable section
namespace Cue.WeylIBP
open Complex Torus AngleSmooth UnitaryRotation WeylCoordinates
  WeylDirections WeylWords WeylJets WeylDrift WeylZero MeasureTheory WeylModel
open AngleCubic (mass)
open ZeroLocus (Point Angles)
open UnitaryRotation.Plane
open scoped ComplexConjugate

variable {c : ℂ} {W : Weight}
def flatMeasure : Measure Angles := volume.restrict cube

theorem cancel (h : Drift c W) (l m a b : ℕ) :
    (∫ t, residual c l m a b (T (0,t)) (D (0,t)) * W (0,t) ∂flatMeasure) = 0 := by
  let f (v : Plane) (p : Point) := V v p * word l m a b (T p) (D p) * W p
  let g (v : Plane) (t : Angles) := dir (along v) (f v) (0,t)
  have hd (v : Plane) :=
    ((WeylJets.speed v).mul (monomial v l m a b)).mul (make (along v) h.nice)
  have hz (v : Plane) : ZeroMean flatMeasure (g v) :=
    WeylJets.cancel v _ (hd v).nice
  have ht : ZeroMean flatMeasure (fun t => total (fun v => g v t)) :=
    (((hz p01).times 2).add ((hz p02).times 2)).add ((hz p12).times 2)
  refine (ht.replace (g := fun t => residual c l m a b (T (0,t)) (D (0,t))*W (0,t)) ?_).zero
  intro t
  have he (v : Plane) : g v t = _ := (hd v).value (0,t)
  simp only [he]
  exact variation h (0,t) _ _ _

theorem phase (a b : ℕ) (hab : a ≠ b) :
    (∫ t, D (0,t)^a * conj (D (0,t))^b * mass (0,t) ∂flatMeasure) = 0 := by
  let z := 3*I*((a:ℂ)-b)
  have hn : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr (by exact_mod_cast hab))
  have h := ((WeylJets.central a b).mul weight_center).cancel cancel_center
  have he : ZeroMean flatMeasure
      (fun t => z * (D (0,t)^a * conj (D (0,t))^b * mass (0,t))) :=
    h.replace (by intro t;unfold z;ring)
  exact (mul_eq_zero.mp ((integral_const_mul z _).symm.trans he.zero)).resolve_left hn

theorem ct : Continuous (fun t => T (0,t)) :=
  niceT.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem cd : Continuous (fun t => D (0,t)) :=
  niceD.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem carried : ∀ᵐ t ∂flatMeasure, t ∈ cube :=
  ae_restrict_mem measurableSet_Icc

theorem finite : IsFiniteMeasure flatMeasure :=
  isFiniteMeasure_restrict.mpr cube_compact.measure_lt_top.ne

def flatData : Model Angles :=
  ⟨flatMeasure,finite,cube,cube_compact,carried,fun t => T (0,t),fun t => D (0,t),
    ct,cd,fun t => normD (0,t)⟩

theorem loop : Loop 4 (table flatData) := by
  refine WeylModel.loop _ (fun l m a b => ?_)
  simpa only [mul_one] using cancel flat l m a b

end Cue.WeylIBP
