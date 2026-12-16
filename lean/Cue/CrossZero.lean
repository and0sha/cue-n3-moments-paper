import Cue.CrossNatPole

/-! # At k=0 the moment is constant, so every nonconstant Taylor coefficient is zero. -/
noncomputable section
namespace Cue.CrossZero
open Complex Filter MeasureTheory Set Cone ResiduePhysical EdgeResidue
open Endpoint Frobenius CrossNatural CrossParam EdgeFactors PrincipalPart Metric
open scoped Topology

open ResidueWindow in
theorem no_pole (i : Bool) (j : ℕ) (hj : 0 < j) :
    HasResidue (EdgeMellin.transform i 0) (-↑j) 0 := by
  have hk : -1 < (0:ℂ).re := by norm_num
  have he : continued 0 (localize i 0) =ᶠ[𝓝 1] EdgeMellin.transform i 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    have hw' : 0 < w.re := hw
    rw [← (mode_mellin (p := 0) (localized i 0) (by simpa using hw')).2,
      ← (actual i hk hw').2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [equality i 0 t ht,Nat.cast_zero]
  have hh := continue_on isPreconnected_univ
    (mode_meromorphic 0 (localized i 0)).meromorphicOn
    (EdgeMellin.meromorphic i hk).meromorphicOn (mem_univ 1) he (mem_univ (-↑j))
  rw [show continued 0 (localize i 0) = ac (localize i 0) by funext; simp [continued]] at hh
  have h : localize i 0 =ᶠ[𝓝 (0:ℝ)] (fun _ => Physical.original 0 1) := by
    have ht : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [WeylCutoff.near,ht.eventually WeylCutoff.near] with t ht₁ ht₂
    simp [localize,ht₁,ht₂,Physical.original]
  have hd : (deriv^[j] (localize i 0)) 0 = 0 := by
    rw [← iteratedDeriv_eq_iterate,h.iteratedDeriv_eq j]
    cases j with
    | zero => omega
    | succ m => simp [iteratedDeriv_const]
  simpa only [hd,zero_div,Nat.cast_zero] using
    Connection.congr_residue (residue_nonpos (localized i 0) j) hh

end Cue.CrossZero
