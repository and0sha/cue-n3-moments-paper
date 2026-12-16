import Cue.BasisModes
import Cue.EdgeProjection

/-! # From six coordinates to the four terms in the paper -/
noncomputable section
namespace Cue.BasisPhysical
open Filter Set BasisRoots BasisModes BasisCoordinates ResiduePhysical ResidueParameter Frobenius
open scoped Topology ContDiff

variable {c : Family} {k : ℂ} {i : Bool}

theorem ray (h : Normalized c) (j : Fin 6) (σ : ℝ) :
    ContDiff ℝ ∞ (fun t => c j (σ*t)) :=
  (h.1 j).comp (contDiff_const.mul contDiff_id)

def pack (h : Normalized c) (σ : ℝ) (v : Fin 6 → ℂ) : Expansion where
  F₀ t := c 0 (σ*t)*v 0 + (t:ℂ)*c 1 (σ*t)*v 1 + (t:ℂ)^2*c 2 (σ*t)*v 2
  F₄ t := c 3 (σ*t)*v 3
  F₃ t := c 4 (σ*t)*v 4
  F₂ t := c 5 (σ*t)*v 5
  h₀ := by
    have a := ray h 0 σ
    have b := ray h 1 σ
    have d := ray h 2 σ
    exact ((a.mul contDiff_const).add (((Complex.ofRealCLM.contDiff).mul b).mul
      contDiff_const)).add (((Complex.ofRealCLM.contDiff.pow 2).mul d).mul contDiff_const)
  h₄ := (ray h 3 σ).mul contDiff_const
  h₃ := (ray h 4 σ).mul contDiff_const
  h₂ := (ray h 5 σ).mul contDiff_const

def Realizes (k : ℂ) (c : Family) (i : Bool) (v : Fin 6 → ℂ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Physical.original k (1 + sign i*t) =
    ∑ j, table k c (sign i) j t * v j

theorem expand (h : Normalized c) {v : Fin 6 → ℂ} (hv : Realizes k c i v) :
    (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] (pack h (sign i) v).physical k := by
  filter_upwards [hv,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t he hp ht
  have hm : t ∈ Ioc (0:ℝ) 1 := ⟨hp,(show t < 1 from ht).le⟩
  rw [he]
  simp [Expansion.physical,pack,mode,indicator_of_mem hm,Fin.sum_univ_succ,
    table,exponent,Complex.cpow_ofNat]
  ring

theorem classical (hk : k ∈ domain) (i : Bool) (hc : 3 < k.re ∨ i = false) :
    ∃ e : Expansion, (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] e.physical k := by
  obtain ⟨c,h,hs⟩ := fundamental hk
  obtain ⟨v,hv⟩ := hs i (fun t => Physical.original k (1+sign i*t)) (OrdFinal.physical hc)
  exact ⟨_,expand h (i := i) hv⟩

end Cue.BasisPhysical
