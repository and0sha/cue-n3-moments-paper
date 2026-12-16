import Cue.Laurent

/-! # Clearing equal powers in a punctured holomorphic identity

Removing j vanishing Taylor terms uses the iterated divided difference.
The value at the centre is the j-th Taylor coefficient. -/
noncomputable section
namespace Cue.SeriesStrip
open Filter Laurent
open scoped Topology
variable {p : ℂ} {f g : ℂ → ℂ} {j : ℕ}

theorem next (hf : AnalyticAt ℂ f p) : AnalyticAt ℂ (dslope f p) p := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨_, hP.has_fpower_series_iterate_dslope_fslope 1⟩

theorem peel (h : f p = 0) (w : ℂ) : (w-p) * dslope f p w = f w := by
  simpa only [smul_eq_mul, h, sub_zero] using sub_smul_dslope f p w

theorem forward (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (he : ∀ᶠ w in 𝓝[≠] p, f w = (w-p)^j * g w) :
    ∀ m ≤ j, coeff p m f = if m = j then g p else 0 := by
  induction j generalizing f with
  | zero =>
    have he' : f =ᶠ[𝓝[≠] p] g := by simpa [EventuallyEq] using he
    intro m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    simp only [if_true]
    exact ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hg.continuousAt).mp he').eq_of_nhds
  | succ j ih =>
    have hg' : AnalyticAt ℂ (fun w => (w-p)^(j+1) * g w) p :=
      ((analyticAt_id.sub analyticAt_const).pow _).mul hg
    have hz : f p = 0 := by
      have h := ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        hg'.continuousAt).mp he).eq_of_nhds
      simpa using h
    have h' : ∀ᶠ w in 𝓝[≠] p, dslope f p w = (w-p)^j * g w := by
      filter_upwards [he,self_mem_nhdsWithin] with w hw hn
      apply mul_left_cancel₀ (sub_ne_zero.mpr (show w ≠ p from hn))
      rw [peel hz,hw,pow_succ',mul_assoc]
    intro m hm
    cases m with
    | zero => simpa [coeff] using hz
    | succ m =>
      simpa only [Nat.succ.injEq, coeff, Function.iterate_succ_apply] using
        ih (next hf) h' m (Nat.le_of_succ_le_succ hm)

theorem backward (hf : AnalyticAt ℂ f p) (h : ∀ m < j, coeff p m f = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ G p = coeff p j f ∧ ∀ w, f w = (w-p)^j * G w := by
  induction j generalizing f with
  | zero => exact ⟨f,hf,rfl,fun w => by simp⟩
  | succ j ih =>
    have hz : f p = 0 := h 0 (Nat.succ_pos _)
    have h' (m : ℕ) (hm : m < j) : coeff p m (dslope f p) = 0 := by
      simpa only [coeff,Function.iterate_succ_apply] using h (m+1) (Nat.succ_lt_succ hm)
    obtain ⟨G,hG,hp,he⟩ := ih (next hf) h'
    refine ⟨G,hG,?_,fun w => ?_⟩
    · simpa only [coeff,Function.iterate_succ_apply] using hp
    · rw [pow_succ', mul_assoc, ← he, peel hz]

end Cue.SeriesStrip
