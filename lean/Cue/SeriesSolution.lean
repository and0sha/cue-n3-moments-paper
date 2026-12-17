import Cue.SeriesEquation
import Cue.JetFinal

/-! # Common normalized Frobenius modes on the two sides of s = 1

One smooth extension of each analytic coefficient series works for
both signs. Its order-j differentiated mode has the prescribed
renormalized limit for every j. -/
noncomputable section
namespace Cue.SeriesSolution
open SeriesGrowth SeriesEquation JetBase Filter Set
open scoped Topology ContDiff

variable {k l : ℂ} {σ : ℝ}

theorem both_of_nonresonant (hk : Cone.Nonresonant k) (hl : Root k l) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧
      (∃ a : ℕ → ℂ, Growth a ∧ c =ᶠ[𝓝 0] value a 1) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (∑ j ∈ Finset.range 7, OrdBase.q k j (↑(1+σ*t)) *
          (σ:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c (σ*y)) t) = 0) ∧
        ∀ j : ℕ, Tendsto (fun t : ℝ => (t:ℂ)^j *
          iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c (σ*y)) t / (t:ℂ)^l)
            (𝓝[>] 0) (𝓝 (falling l j)) := by
  obtain ⟨N,A,_,_,hf,hm⟩ := JetFinal.modes_of_nonresonant hk
  obtain ⟨a,R,hR,h₀,ha,hr⟩ := hm l hl
  have h := initial hR ha
  obtain ⟨c,hc,he⟩ := h.extend 1
  refine ⟨c,hc,he.eq_of_nhds.trans ((zero _ _).trans h₀),⟨a,h,he⟩,fun σ hs => ?_⟩
  have he' : (fun y => c (σ*y)) =ᶠ[𝓝 0] value a σ := by
    have ht : Tendsto (fun t => σ*t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun t => σ*t)).tendsto 0
    filter_upwards [ht.eventually he] with t ht'
    simpa [value,x] using ht'
  exact ⟨equation hf hr h he' hs,SeriesJets.limit h h₀ he' l⟩

theorem both (hk : k ∈ ResidueParameter.domain) (hl : Root k l) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧
      (∃ a : ℕ → ℂ, Growth a ∧ c =ᶠ[𝓝 0] value a 1) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (∑ j ∈ Finset.range 7, OrdBase.q k j (↑(1+σ*t)) *
          (σ:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c (σ*y)) t) = 0) ∧
        ∀ j : ℕ, Tendsto (fun t : ℝ => (t:ℂ)^j *
          iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c (σ*y)) t / (t:ℂ)^l)
            (𝓝[>] 0) (𝓝 (falling l j)) :=
  both_of_nonresonant hk.2 hl

theorem exists_mode (hk : k ∈ ResidueParameter.domain) (hl : Root k l) (hs : σ = 1 ∨ σ = -1) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c 0 = 1 ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, (∑ j ∈ Finset.range 7, OrdBase.q k j (↑(1+σ*t)) *
        (σ:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t) = 0) ∧
      ∀ j : ℕ, Tendsto (fun t : ℝ => (t:ℂ)^j *
        iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t / (t:ℂ)^l)
          (𝓝[>] 0) (𝓝 (falling l j)) := by
  obtain ⟨c,hc,h₀,_,he⟩ := both hk hl
  exact ⟨fun t => c (σ*t),hc.comp (contDiff_const.mul contDiff_id),by simpa using h₀,he σ hs⟩

end Cue.SeriesSolution
