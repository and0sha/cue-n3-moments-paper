import Cue.WeylBox
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Physical Weyl moments, Lebesgue measure ds
Use the full Jacobian formula with measurable integrands. No continuity
of the individual angular periods at a wall is assumed. -/
noncomputable section
namespace Cue.WeylStrip
open MeasureTheory Set Filter ZeroLocus Torus TestFamily WeylBox
open scoped Topology

variable {l r : ℝ} {k : ℂ} {φ : ℝ → ℂ}

def rad (t : ℝ) := Real.exp (-t)
def P (p : Point) := base p * Real.exp (-2*p.1)
def V (φ : ℝ → ℂ) (p : Point) :=
  φ (rad p.1) * (rad p.1 : ℂ) * (density p:ℂ) / (6 * (2 * (Real.pi:ℂ))^3)
def joint (k : ℂ) (φ : ℝ → ℂ) (p : Point) := (P p:ℂ)^k * V φ p

theorem absolute (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Continuous φ) :
    IntegrableOn (joint k φ) (box l r) := by
  let ψ (t : ℝ) := Complex.exp ((↑(-2*t : ℝ):ℂ) * k) * φ (rad t) * (rad t:ℂ) /
    (6 * (2 * (Real.pi:ℂ))^3)
  have hc : Continuous ψ := by unfold ψ rad; fun_prop
  have he : joint k φ = fun p => WeylBox.kernel k p * ψ p.1 := by
    funext p
    simp only [joint,P,WeylBox.kernel,ψ,V,Complex.ofReal_mul,base,
      Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    push_cast
    ring
  rw [he]
  exact weighted l r (WeylBox.absolute hlr hk) hc

theorem analytic (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Continuous φ) :
    AnalyticAt ℂ (Haar.weak l r φ) k := by
  obtain ⟨b,hb,hbk⟩ := exists_between hk
  exact Haar.analytic_above (P := P) (W := V φ) (compact l r)
    (continuous_base.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
    ((PairNextAE.weak l r).mono fun _ h => Or.inl h) b
    (absolute (k := (b:ℂ)) hlr hb hφ) hbk

private theorem image (hl : 0 < l) (hlr : l ≤ r) :
    rad '' Icc (-Real.log r) (-Real.log l) = Icc l r := by
  ext s
  constructor
  · rintro ⟨t,⟨ha,hb⟩,rfl⟩
    unfold rad
    exact ⟨(Real.log_le_iff_le_exp hl).mp (by linarith),
      (Real.le_log_iff_exp_le (hl.trans_le hlr)).mp (by linarith)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨-Real.log s, ⟨neg_le_neg (Real.log_le_log (hl.trans_le ha) hb),
      neg_le_neg (Real.log_le_log hl ha)⟩,by simp only [rad,neg_neg,Real.exp_log (hl.trans_le ha)]⟩

private theorem rad_deriv (t : ℝ) : HasDerivAt rad (-rad t) t := by
  apply (hasDerivAt_id' t).neg.exp.congr_deriv
  simp [rad]

private theorem inj : Function.Injective rad :=
  fun _ _ h => neg_injective (Real.exp_injective h)

theorem angular (k : ℂ) (φ : ℝ → ℂ) (t : ℝ) :
    (∫ a in cube, joint k φ (t,a)) =
      |-rad t| • (Physical.original k (rad t) * φ (rad t)) := by
  have he (a : Angles) : P (t,a) =
      ‖deriv (Physical.Λ a) (Real.sqrt (rad t) : ℂ)‖^2 := Physical.weak_base (t,a)
  rw [abs_neg,abs_of_pos (show 0 < rad t from Real.exp_pos _), Complex.real_smul,
    Physical.original,← integral_const_mul,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  simp only [joint,V,he,density]
  ring

theorem physical (hl : 0 < l) (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Continuous φ) :
    IntegrableOn (fun s => Physical.original k s * φ s) (Icc l r) ∧
    (∫ s in l..r, Physical.original k s * φ s) =
      Haar.weak (-Real.log r) (-Real.log l) φ k := by
  have hi := absolute (Bernstein.order hl hlr) hk hφ
  have hp := hi
  rw [IntegrableOn,box,Measure.volume_eq_prod,← Measure.prod_restrict] at hp
  rw [Measure.volume_eq_prod] at hi
  have hd (t : ℝ) (_ : t ∈ Icc (-Real.log r) (-Real.log l)) :=
    (rad_deriv t).hasDerivWithinAt (s := Icc (-Real.log r) (-Real.log l))
  rw [intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc,← image hl hlr,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd inj.injOn,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd inj.injOn]
  simp_rw [← angular]
  refine ⟨hp.integral_prod_left,?_⟩
  change _ = ∫ p in box (-Real.log r) (-Real.log l), joint k φ p
  rw [Measure.volume_eq_prod (α := ℝ) (β := Angles),box,setIntegral_prod _ hi]

theorem analytic_ds (hl : 0 < l) (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Continuous φ) :
    AnalyticAt ℂ (fun z => ∫ s in l..r, Physical.original z s * φ s) k := by
  apply (analytic (Bernstein.order hl hlr) hk hφ).congr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with z hz
  exact (physical hl hlr hz hφ).2.symm

theorem agreement (hl : 0 < l) (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Test l r φ) :
    (Bernstein.family hl hlr).eval k φ = ∫ s in l..r, Physical.original k s * φ s :=
  WeylBox.unique (F := fun z => (Bernstein.family hl hlr).eval z φ)
    (G := fun z => ∫ s in l..r, Physical.original z s * φ s)
    (fun _ hz => Bernstein.holomorphic hl hlr hz _ hφ)
    (fun _ hz => analytic_ds hl hlr hz hφ.1.continuous)
    (Bernstein.extends_weyl hl hlr _ hφ) hk

theorem eq32 (hl : 0 < l) (hlr : l ≤ r) (hk : -1 < k.re) (hφ : Test l r φ) :
    (∫ s in l..r, Physical.original k s * Lebesgue.transpose k φ s) = 0 := by
  rw [← agreement hl hlr hk ((transpose_family hφ).test k)]
  exact Bernstein.weak_half_plane hl hlr hk hφ

end Cue.WeylStrip
