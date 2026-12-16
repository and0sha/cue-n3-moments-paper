import Cue.PositiveStrip

/-! # Positivity at the abscissa of convergence for the exterior integral -/
noncomputable section
namespace Cue.PositiveMellin
open MeasureTheory Set Filter EdgeWeak EdgeTranspose ResiduePhysical EdgeSeq
open FirstTransfer EdgeResidue WeylCutoff EdgeMellin
open scoped Topology

variable {b p d : ℝ} {G : ℂ → ℂ}

def P (s : ℝ) := t (sign false) s
def V (b s : ℝ) := ‖Physical.original (b:ℂ) s * weight (sign false) 15 s‖ *
  Real.smoothTransition (2-4*P s)

theorem pos (b s : ℝ) : 0 ≤ (Physical.original (b:ℂ) s).re := by
  rw [MellinPositive.positive_integral,Complex.ofReal_re]
  exact mul_nonneg MellinPositive.c_pos.le (integral_nonneg fun _ => norm_nonneg _)

theorem V_eq (b : ℝ) {s : ℝ} (hs : s ∈ I false) :
    V b s = (Physical.original (b:ℂ) s).re * P s ^ (15:ℝ) *
      Real.smoothTransition (2-4*P s) := by
  have hn : ‖Physical.original (b:ℂ) s‖ = (Physical.original (b:ℂ) s).re := by
    have hp := pos b s
    rw [MellinPositive.positive_integral,Complex.ofReal_re] at hp
    rw [MellinPositive.positive_integral,Complex.norm_of_nonneg hp,Complex.ofReal_re]
  rw [V,norm_mul,hn,weight,Complex.norm_cpow_eq_rpow_re_of_pos (inside hs).1]
  norm_num [P]

theorem finite (hb : (b:ℂ) ∈ strip) : IntegrableOn (V b) (I false) := by
  have hc : Continuous (fun s => Real.smoothTransition (2-4*P s)) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub
      (continuous_const.mul (t_cont _).continuous))
  apply (PositiveStrip.bound hb).norm.mono'
    (((PositiveStrip.bound hb).norm.aestronglyMeasurable).mul hc.aestronglyMeasurable)
  filter_upwards with s
  simp only [Pi.mul_apply,norm_mul,norm_norm]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _)

theorem rewrite (b : ℝ) (z : ℂ) :
    mellin (physical false χ b) (16+z) =
      ∫ s in I false, (P s:ℂ)^z * (V b s:ℂ) := by
  rw [← initial_eq]
  apply integral_congr_ae
  filter_upwards [ae false] with s hs
  have hp : 0 < P s := (inside hs).1
  change Physical.original b s * ((P s:ℂ)^(16+z-1) * χ (P s)) = _
  have he : ((Physical.original b s).re : ℂ) = Physical.original b s := by
    rw [MellinPositive.positive_integral,Complex.ofReal_re]
  rw [V_eq b hs,Complex.ofReal_mul,Complex.ofReal_mul,he,Complex.ofReal_cpow hp.le,
    show (16:ℂ)+z-1 = z+↑(15:ℝ) by push_cast;ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne'),χ]
  ring

theorem recovery (hb : (b:ℂ) ∈ strip) (hd : 0 < d) (hl : -d < p - 16) (hu : p ≤ 16)
    (ha : ∀ w : ℂ, 16-d < w.re → AnalyticAt ℂ G w)
    (he : ∀ w : ℂ, 16 < w.re → G w = mellin (physical false χ b) w) :
    IntegrableOn (fun s => P s ^ (p-16) * V b s) (I false) := by
  have hv := (finite hb).aestronglyMeasurable
  let U := hv.mk (V b)
  have hu' : V b =ᵐ[volume.restrict (I false)] U := hv.ae_eq_mk
  have hU : ∀ᵐ s ∂volume.restrict (I false), 0 ≤ U s := by
    filter_upwards [hu'] with s h
    rw [← h]
    exact mul_nonneg (norm_nonneg _) (Real.smoothTransition.nonneg _)
  have hp : ∀ᵐ s ∂volume.restrict (I false), 0 < P s ∧ Real.log (P s) ≤ 0 :=
    (ae false).mono fun _ hs => ⟨(inside hs).1,
      Real.log_nonpos (inside hs).1.le (inside hs).2.le⟩
  let L (u : ℂ) := (16:ℂ) + d*u
  have hs (u : ℂ) (h : ‖1-u‖ < 2) : AnalyticAt ℂ (fun v => G (L v)) u := by
    have hre := Complex.re_le_norm (1-u)
    rw [Complex.sub_re,Complex.one_re] at hre
    have hh : 16-d < (L u).re := by norm_num [L];nlinarith
    exact (ha _ hh).comp (f := L) (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have ht (u : ℂ) (h : ‖1-u‖ < 1) :
      G (L u) = ∫ s in I false, (P s:ℂ)^((d:ℂ)*u) * (U s:ℂ) := by
    have hre := Complex.re_le_norm (1-u)
    rw [Complex.sub_re,Complex.one_re] at hre
    rw [he _ (by norm_num [L];nlinarith),show L u = 16+d*u by rfl,rewrite]
    exact integral_congr_ae (hu'.mono fun _ hv' => by simp only [hv'])
  have hi := BasisLandau.scale hd (P := P) (t_cont _).continuous.measurable
    ((finite hb).congr hu') hv.measurable_mk hU hp hs ht hl (by linarith)
  apply hi.congr
  filter_upwards [hp,hu'] with s h h'
  rw [Real.rpow_def_of_pos h.1,h']

end Cue.PositiveMellin
