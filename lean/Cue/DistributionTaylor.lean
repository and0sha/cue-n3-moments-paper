import Cue.DistributionDisk
import Mathlib.Analysis.Complex.Liouville

/-! # Taylor coefficients are continuous on the full test space -/
noncomputable section
namespace Cue.DistributionTaylor
open TopologicalSpace Filter Set Metric DistributionTests DistributionDisk Complex
open scoped Topology ContDiff Distributions

variable {Ω : Opens ℝ} {H : Family Ω} {a z : ℂ} {r : ℝ}

def coeff (H : Family Ω) (a : ℂ) (n : ℕ) (φ : Tests Ω) :=
  iteratedDeriv n (H φ) a / (n.factorial:ℂ)

theorem estimate (h : Disk H a r) (n : ℕ) (φ : Tests Ω)
    {C : ℝ} (hc : ∀ z ∈ closedBall a r, ‖H φ z‖ ≤ C) :
    ‖coeff H a n φ‖ * r^n ≤ C := by
  have hu := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.pos
    ((h.diff φ).diffContOnCl_ball (Subset.refl _)) (fun z hz => hc z (sphere_subset_closedBall hz))
  rw [coeff,norm_div,norm_natCast,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm C]
  exact (le_div_iff₀ (pow_pos h.pos n)).mp hu

def linear (h : Disk H a r) (n : ℕ) : Tests Ω →ₗ[ℂ] ℂ where
  toFun := coeff H a n
  map_add' φ ψ := by
    have he : H (φ+ψ) =ᶠ[𝓝 a] fun z => H φ z + H ψ z :=
      by filter_upwards [closedBall_mem_nhds a h.pos] with z hz using h.add φ ψ z hz
    simp only [coeff,he.iteratedDeriv_eq,iteratedDeriv_fun_add
      (h.hol φ _ h.center).contDiffAt (h.hol ψ _ h.center).contDiffAt,add_div]
  map_smul' c φ := by
    have he : H (c • φ) =ᶠ[𝓝 a] fun z => c * H φ z :=
      by filter_upwards [closedBall_mem_nhds a h.pos] with z hz using h.scale c φ z hz
    simp only [coeff,he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,RingHom.id_apply,
      smul_eq_mul,mul_div_assoc]

def coefficient (h : Disk H a r) (n : ℕ) : Dual Ω :=
  lift (linear h n) (by
    intro K hK
    obtain ⟨N,C,hC,hu⟩ := h.bound K hK
    have hr := h.pos
    refine ⟨N,C/r^n,by positivity,fun φ hp M hM hm => ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hr _)]
    exact estimate h n φ (hu φ hp M hM hm))

theorem scalar (h : Disk H a r) (hz : z ∈ ball a r) (φ : Tests Ω) :
    HasSum (fun n : ℕ => (z-a)^n * coefficient h n φ) (H φ z) := by
  have ht := hasSum_taylorSeries_on_ball ((h.diff φ).mono ball_subset_closedBall) hz
  refine ht.congr_fun ?_
  intro n
  change (z-a)^n * coeff H a n φ = _
  simp only [coeff,smul_eq_mul,div_eq_mul_inv]
  ring

theorem majorant (h : Disk H a r) (φ : Tests Ω) (C : ℝ) (hC : ‖h.values φ‖ ≤ C)
    (n : ℕ) (z : ℂ) :
    ‖(z-a)^n * coefficient h n φ‖ ≤ C * (‖z-a‖/r)^n := by
  have he : ‖coefficient h n φ‖ * r^n ≤ C := estimate h n φ fun w hw =>
    ((h.values φ).norm_coe_le_norm ⟨w,hw⟩).trans hC
  have hr := h.pos
  rw [norm_mul,norm_pow,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),
    mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Cue.DistributionTaylor
