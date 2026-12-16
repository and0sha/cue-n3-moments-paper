import Cue.BasisPhysical
import Cue.OrdPoint

/-! # Exact pointwise expansion of the Weyl moment on both sides
The same normalized series serve on both rays. Each singular coefficient
is an actual Mellin residue. No estimate of the moment is assumed. -/
noncomputable section
namespace Cue.BasisMoment
open Complex Filter Set BasisRoots BasisModes BasisPhysical ResiduePhysical ResidueParameter
open EdgeResidue EdgeProjection Frobenius Cone
open scoped Topology

variable {k : ℂ} {i : Bool} {e : Expansion}

theorem approx (he : (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] e.physical k)
    (b : ℝ) : Approx i k e b := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [he] with t ht
  simp only [ht,sub_self,norm_zero,zero_mul,le_refl]

theorem expansion (hk : k ∈ domain) (i : Bool) :
    ∃ e : Expansion, (fun t : ℝ => Physical.original k (1+sign i*t)) =ᶠ[𝓝[>] 0] e.physical k ∧
      (∀ b : ℝ, Approx i k e b) ∧ e.F₄ 0 = amplitude i .triple k ∧
      e.F₃ 0 = amplitude i .radial k ∧ e.F₂ 0 = amplitude i .pair k := by
  obtain ⟨c,h,hs⟩ := fundamental hk
  obtain ⟨v,hv⟩ := hs i (fun t => Physical.original k (1+sign i*t)) (OrdPoint.physical i hk.1)
  have he := expand h (k := k) (i := i) hv
  exact ⟨_,he,approx he,coefficients hk (sub_one_lt _) (approx he _)⟩

theorem identified (hk : k ∈ domain) {c : Family} (h : Normalized c) {v : Fin 6 → ℂ}
    (hv : Realizes k c i v) :
    v 3 = amplitude i .triple k ∧ v 4 = amplitude i .radial k ∧ v 5 = amplitude i .pair k := by
  have ha := coefficients hk (sub_one_lt _) (approx (expand h hv) _)
  simpa [pack,h.2.1] using ha

theorem both (hk : k ∈ domain) :
    ∃ (c : Family) (v : Bool → Fin 6 → ℂ), Normalized c ∧
      ∀ i : Bool, Realizes k c i (v i) ∧
        v i 3 = amplitude i .triple k ∧ v i 4 = amplitude i .radial k ∧
        v i 5 = amplitude i .pair k := by
  obtain ⟨c,h,hs⟩ := fundamental hk
  choose v hv using fun i => hs i (fun t => Physical.original k (1+sign i*t))
    (OrdPoint.physical i hk.1)
  exact ⟨c,v,h,fun i => ⟨hv i,identified hk h (i := i) (hv i)⟩⟩

theorem ratios {z : ℂ} (hs : EdgeRatios.Samples z) (hk : k ∈ domain) :
    ∃ L R : Expansion,
      ((fun t : ℝ => Physical.original k (1-t)) =ᶠ[𝓝[>] 0] L.physical k) ∧
      ((fun t : ℝ => Physical.original k (1+t)) =ᶠ[𝓝[>] 0] R.physical k) ∧
      L.F₄ 0 = R.F₄ 0 ∧ (R.F₄ 0 ≠ 0 → L.F₄ 0 / R.F₄ 0 = 1) ∧
      R.F₃ 0 ≠ 0 ∧ R.F₂ 0 ≠ 0 ∧ L.F₃ 0 / R.F₃ 0 = 2 * cos (Real.pi*k) ∧
      L.F₂ 0 / R.F₂ 0 = -cot (Real.pi*k) := by
  obtain ⟨L,hl,hl',_⟩ := expansion hk true
  obtain ⟨R,hr,hr',_⟩ := expansion hk false
  exact ⟨L,R,by simpa [sign,sub_eq_add_neg] using hl,by simpa [sign] using hr,
    EdgeProjection.ratios hs hk (sub_one_lt _) (sub_one_lt _) (hl' _) (hr' _)⟩

end Cue.BasisMoment
