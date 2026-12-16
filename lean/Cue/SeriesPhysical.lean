import Cue.EdgeProjection

/-! # Ordinary Mellin terms of a finite two-sided approximation -/
noncomputable section
namespace Cue.SeriesPhysical
open Complex Filter Cone Connection Mellin ResidueParameter ResidueWindow
open ResiduePhysical EdgeResidue Frobenius Asymptotics Endpoint
open scoped Topology Real

variable {k z : ℂ} {i : Bool} {b : ℝ} {e : Expansion}

/-- For an arbitrary truncation depth only negativity is needed to compare
Mellin transforms on the right half-plane. -/
theorem original' {f : ℝ → ℂ} (h : finite b f k e) (hk : -1 < k.re) (hb : b < 0)
    (hz : 0 < z.re) : HasMellin f z (transform e f k z) := by
  obtain ⟨hf,he⟩ := e.original hk hz
  have h' := Tail.converges h (show z ∈ region b from lt_trans hb hz)
  have hm := hasMellin_add hf h'
  rw [show (fun t => e.physical k t + (f t - e.physical k t)) = f by
    funext; ring, he] at hm
  exact hm

theorem ordinary {j : ℕ} (hk : -1 < k.re) (hb : b < -(j:ℝ))
    (h : EdgeProjection.Approx i k e b)
    (h₄ : ∀ n : ℕ, -(j:ℂ) - w₄ k + n ≠ 0)
    (h₃ : ∀ n : ℕ, -(j:ℂ) - w₃ k + n ≠ 0)
    (h₂ : ∀ n : ℕ, -(j:ℂ) - w₂ k + n ≠ 0) :
    HasResidue (EdgeMellin.transform i k) (-↑j)
      (iteratedDeriv j e.F₀ 0 / (j.factorial : ℂ)) := by
  have hf : finite b (physical i WeylCutoff.χ k) k e := by
    apply WeylCutoff.finite hk
    refine IsBigO.congr' h ?_ (EventuallyEq.refl _ _)
    filter_upwards [WeylCutoff.near.filter_mono nhdsWithin_le_nhds] with t ht
    simp [physical,Strip.physical,ht]
  have hb' : b < 0 := hb.trans_le (neg_nonpos.mpr (Nat.cast_nonneg _))
  have he : transform e (physical i WeylCutoff.χ k) k =ᶠ[𝓝 1] EdgeMellin.transform i k := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    exact (original' hf hk hb' hw).2.symm.trans (actual i hk hw).2
  have hp : -(j:ℂ) ∈ region b := by simpa [region]
  have hs := continue_on (connected_region b) (meromorphic hf)
    (EdgeMellin.meromorphic i hk).meromorphicOn (show 1 ∈ region b from hb'.trans (by norm_num)) he hp
  refine congr_residue ?_ hs
  have h₀ : HasResidue (continued 0 e.F₀) (-↑j)
      (iteratedDeriv j e.F₀ 0 / (j.factorial : ℂ)) := by
    simpa only [show continued 0 e.F₀ = ac e.F₀ by funext; simp [continued],
      iteratedDeriv_eq_iterate] using residue_nonpos e.h₀ j
  have hx := (((h₀.add (mode_off e.h₄ h₄)).add (mode_off e.h₃ h₃)).add
    (mode_off e.h₂ h₂)).add (zero_residue (Tail.analytic hf hp))
  simp only [add_zero] at hx
  exact hx

end Cue.SeriesPhysical
