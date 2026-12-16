import Cue.BasisMoment

/-! # Isolating the only obstruction to cancellation
HasResidue allows a removable singularity. Here we exhibit an actual
analytic germ on the full disk after subtracting the simple fraction. -/
noncomputable section
namespace Cue.PrincipalPart
open Filter Endpoint EdgeCharts
open scoped Topology

variable {F G : ℂ → ℂ} {p a b : ℂ}

def Regular (p : ℂ) (F : ℂ → ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ F =ᶠ[𝓝[≠] p] g

theorem sub (hf : HasResidue F p a) (hg : HasResidue G p b) :
    HasResidue (fun w => F w - G w) p (a-b) := by
  obtain ⟨f,hf,rfl,he⟩ := hf
  obtain ⟨g,hg,rfl,he'⟩ := hg
  refine ⟨_,hf.sub hg,rfl,?_⟩
  filter_upwards [he,he'] with w hw hw'
  simp only [Pi.sub_apply,hw,hw',mul_sub]

theorem scale (hf : HasResidue F p a) (c : ℂ) :
    HasResidue (fun w => c * F w) p (c*a) := by
  obtain ⟨f,hf,rfl,he⟩ := hf
  refine ⟨_,analyticAt_const.mul hf,rfl,?_⟩
  filter_upwards [he] with w hw
  simp only [Pi.mul_apply,hw]
  ring

theorem split (hf : HasResidue F p a) :
    Regular p (fun w => F w - a/(w-p)) := by
  obtain ⟨f,hf,rfl,he⟩ := hf
  obtain ⟨_,hp⟩ := hf
  refine ⟨dslope f p,hp.has_fpower_series_dslope_fslope.analyticAt,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with w hw hn
  have ht := sub_smul_dslope f p w
  rw [smul_eq_mul,hw] at ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show w ≠ p from hn))
  rw [ht,mul_sub,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]

theorem test (hf : Regular p F) : Test p F := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨‖g p‖+1,Eventually.frequently ?_⟩
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds (hg.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖g p‖)))] with w hw hw'
  rw [hw]
  exact le_of_lt hw'

theorem zero (hf : HasResidue F p a) (ht : Test p F) : a = 0 := by
  apply equal hf (zero_residue (F := fun _ => 0) analyticAt_const)
  simpa using ht

theorem iff_zero (hf : HasResidue F p a) : Regular p F ↔ a = 0 := by
  refine ⟨fun h => zero hf (test h),?_⟩
  rintro rfl
  simpa using split hf

end Cue.PrincipalPart
