import Cue.StepSimple
import Cue.CrossBasic

/-! The possible collision w₃ − 4 = w₄ at k = 0.
A double zero of the leading amplitude absorbs the possible simple pole. -/
noncomputable section
namespace Cue.StepFourth
open Filter StepMode StepUniform EdgeResidue ResidueParameter Endpoint Complex
open scoped Topology Real

theorem vanish
    (h : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] 0,
      amplitude false .radial z = (z-(0:ℂ))^2*H z)
    (hr : ∀ z ∈ domain, amplitude true .radial z =
      (2*cos (π*z))*amplitude false .radial z) (i : Bool) :
    ∃ R : ℂ → ℂ, Tendsto R (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ z in 𝓝[≠] 0, HasResidue (EdgeMellin.transform i z) (Cone.w₃ z - 4) (R z) := by
  obtain ⟨H,hH,he⟩ := h
  obtain ⟨M,A,ha⟩ := exists_uniform
  obtain ⟨L,hL⟩ := StepSimple.bound ha
  let F (z : ℂ) := if i then 2*cos (π*z) else 1
  have hf : Continuous F := by cases i <;> simp [F] <;> fun_prop
  have hu : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hu.mul hL
  have hv : Tendsto (fun z => z * (z * radial M A z 4) * (F z * H z)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ht.mul ((hf.continuousAt.mul hH.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine ⟨_,hv,?_⟩
  filter_upwards [CrossBasic.nearby (show -1 < (0:ℂ).re by norm_num),he] with z hz he'
  have hh : amplitude i .radial z = F z * (z ^ 2 * H z) := by
    cases i <;> simp [F,hr z hz,he']
  have hs := residue ha hz i
  rw [hh] at hs
  convert hs using 1
  ring

end Cue.StepFourth
