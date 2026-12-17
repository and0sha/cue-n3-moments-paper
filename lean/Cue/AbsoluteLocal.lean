import Cue.AbsoluteCharts

/-! # A local expression throughout the Mellin window for the combined charts

At the leading points the two models cancel the complete principal parts.
At a strictly translated point one of the allowed denominators suffices.
Elsewhere the split model J is already an allowed term. -/
noncomputable section
namespace Cue.AbsoluteLocal
open Mellin Cone ResidueParameter ResidueTerms ResidueOuter WallMaps
open AbsoluteCharts ResiduePhysical ResidueNormalized WallResidual Endpoint
open Connection

variable {k p : ℂ} {r δ h b : ℝ}

theorem away (i : Bool) (s : Profiles)
    (hu : ∀ n : ℕ, p-w₄ k+n ≠ 0)
    (hv : ∀ n : ℕ, 2*(p-w₃ k)+n ≠ 0)
    (hw : ∀ n : ℕ, p-w₂ k+n ≠ 0) :
    Local k p (model s k i) := by
  let S := Strip.scaled k s
  have ha := (ac_regular S.h₄ hu).comp (f := fun w => w-w₄ k)
    (analyticAt_id.sub analyticAt_const)
  have hb := (ac_regular S.h₃ hv).comp (f := fun w => 2*(w-w₃ k))
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hc := (ac_regular S.h₂ hw).comp (f := fun w => w-w₂ k)
    (analyticAt_id.sub analyticAt_const)
  exact .term (.add (.hol ha) (.mul (.model i) (.add (.hol hb) (.hol hc))))

theorem all_windows (hr : 0 < r) (hk : k ∈ domain) :
    WallMaps.Class δ r h k (firstExterior k) b := by
  intro i p hp
  by_contra hn
  have hm := WallMaps.meromorphic hr hk.1 δ h i (firstExterior k) p
  have hf : ¬ Face k p := fun h' => hn (at_face hr hk i h')
  have hu (n : ℕ) : p-w₄ k+n ≠ 0 := by
    intro e
    cases n
    · exact hf (.inr (.inr (by simpa [sub_eq_zero] using e)))
    · rename_i j
      apply hn (shifted (.regular j) (a := 1) one_ne_zero ?_ hm)
      intro z
      linear_combination e
  have hv (n : ℕ) : 2*(p-w₃ k)+n ≠ 0 := by
    intro e
    cases n
    · apply hf
      exact .inr (.inl (by push_cast at e;linear_combination e/2))
    · rename_i j
      apply hn (shifted (.radial j) (a := 2) (by norm_num) ?_ hm)
      intro z
      linear_combination e
  have hw (n : ℕ) : p-w₂ k+n ≠ 0 := by
    intro e
    cases n
    · exact hf (.inl (by simpa [sub_eq_zero] using e))
    · rename_i j
      apply hn (shifted (.pair j) (a := 1) one_ne_zero ?_ hm)
      intro z
      linear_combination e
  have he : AnalyticAt ℂ (EdgeMellin.transform i k) p := by
    by_contra hx
    obtain ⟨j,hj|hj|hj|hj⟩ := EdgeMellin.candidate hk.1 hx
    · apply hp.2.1 (-(j:ℤ))
      push_cast
      linear_combination hj
    · exact hu j (by linear_combination hj)
    · exact hv (2*j) (by push_cast;linear_combination 2*hj)
    · exact hw j (by linear_combination hj)
  exact hn (AbsoluteCharts.sub
    (AbsoluteCharts.sub (.term (.hol he)) (local_error hr hk.1 δ h i b p hp))
    (away i (profiles k (firstExterior k) (WallCut.ψ h)) hu hv hw))

theorem patches (hv : Valid δ r h) (hk : k ∈ domain) (hs : k.re < -1/2) (i : Bool) :
    Nonempty (WeylCutoff.Patch i k (firstExterior k) (WallCut.ψ h) b) :=
  WallMaps.patch hv hk.1 hs (all_windows hv.1 hk) i

end Cue.AbsoluteLocal
