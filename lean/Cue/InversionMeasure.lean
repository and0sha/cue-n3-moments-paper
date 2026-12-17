import Cue.InversionDual
import Cue.MatrixWeyl

/-! # The physical integrals and the change from ds to du -/
noncomputable section
namespace Cue.InversionMeasure
open TopologicalSpace Filter Set MeasureTheory DistributionTests DistributionDisk
  DistributionOrder DistributionAxis InversionWeight InversionAnalytic InversionDual Complex
open scoped Topology ContDiff

def F (k : ℂ) (u : ℝ) := (9:ℂ)^(-k) * (u:ℂ)^(2*k) * MatrixWeyl.moment k u⁻¹

def N : Family axis := transform (-L) 2 M

theorem log_form (k : ℂ) (t : ℝ) : F k (Real.exp t) = Haar.moment t k := by
  rw [F,MatrixWeyl.value,← Real.exp_neg,Physical.moment_eq]

theorem weight (k : ℂ) {s : ℝ} (hs : 0 < s) :
    W (-L) 2 k s = (↑((s^2)⁻¹) : ℂ) * ((9:ℂ)^(-k) * (s⁻¹:ℝ)^(2*k : ℂ)) := by
  have hi : 0 < s⁻¹ := inv_pos.mpr hs
  have he : (↑((s^2)⁻¹) : ℂ) = exp (-(2*(Real.log s:ℂ))) := by
    rw [ofReal_inv,ofReal_pow,exp_neg,show (2:ℂ) = ↑(2:ℕ) by norm_num,exp_nat_mul,
      ← ofReal_exp,Real.exp_log hs]
  rw [W,logSlope,L,he,cpow_def_of_ne_zero (by norm_num : (9:ℂ) ≠ 0),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hi.ne'),← ofReal_log hi.le,
    Real.log_inv,ofReal_neg,← exp_add,← exp_add]
  congr 1
  ring

theorem formula (k : ℂ) (φ : Test) {s : ℝ} (hs : 0 < s) :
    |-(s^2)⁻¹| • (F k s⁻¹ * φ s⁻¹) = MatrixWeyl.moment k s * T (-L) 2 k φ s := by
  rw [abs_neg,abs_of_pos (by positivity : 0 < (s^2)⁻¹),Complex.real_smul,F,inv_inv,
    InversionWeight.eval,weight k hs]
  ring

theorem integral_s {k : ℂ} (hk : -1 < k.re) (φ : Test) :
    IntegrableOn (fun s => MatrixWeyl.moment k s * φ s) (Ioi 0) ∧
    value M k φ = ∫ s in Ioi 0, MatrixWeyl.moment k s * φ s := by
  rw [MatrixWeyl.identity]
  have h := DistributionPoles.agreement φ hk
  refine ⟨h.1.integrableOn,h.2.trans ?_⟩
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun _ hs => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport (fun ht => hs (φ.tsupport_subset ht)))

theorem integral_u {k : ℂ} (hk : -1 < k.re) (φ : Test) :
    IntegrableOn (fun u => F k u * φ u) (Ioi 0) ∧
    value N k φ = ∫ u in Ioi 0, F k u * φ u := by
  have hi : (fun s : ℝ => s⁻¹) '' (Ioi 0) = Ioi 0 := by
    ext t
    rw [image_inv_eq_inv,Set.mem_inv,mem_Ioi,mem_Ioi,inv_pos]
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(s^2)⁻¹) (Ioi 0) s :=
    fun _ hs => (hasDerivAt_inv (ne_of_gt hs)).hasDerivWithinAt
  have he := integral_s hk (T (-L) 2 k φ)
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inv_injective.injOn
    (fun u => F k u * φ u)
  have hu := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn (fun u => F k u * φ u)
  rw [hi] at hh hu
  constructor
  · exact hu.mpr (he.1.congr_fun (fun _ h => (formula k φ h).symm) measurableSet_Ioi)
  · rw [N,InversionLaurent.eval _ _ (DistributionPoles.half hk),he.2,hh]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ h => (formula k φ h).symm)

end Cue.InversionMeasure
