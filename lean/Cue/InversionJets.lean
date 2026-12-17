import Cue.InversionTest

/-! # Uniform estimates on all finite jets under weighted inversion -/
noncomputable section
namespace Cue.InversionJets
open TopologicalSpace Filter Set DistributionTests DistributionAxis InversionTest
open scoped Topology ContDiff

variable {w : Weight} {K : Set ℝ} {Z : Set ℂ} {N : ℕ} {B : ℝ}

theorem sub (φ : Test) : tsupport (deriv φ) ⊆ tsupport φ := by
  intro x
  contrapose
  simp only [notMem_tsupport_iff_eventuallyEq]
  exact WeakParts.vanish_deriv

def diff (φ : Test) : Test :=
  ⟨deriv φ,(contDiff_infty_iff_deriv.mp φ.contDiff).2,
    IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) (sub φ),
    (sub φ).trans φ.tsupport_subset⟩

theorem down {φ : Test} (h : JetBound φ (N+1) B) : JetBound (diff φ) N B := by
  intro j hj t
  have he := h (j+1) (by omega) t
  rw [iteratedDeriv_succ'] at he
  exact he

theorem mono {φ : Test} {n : ℕ} (hn : n ≤ N) (h : JetBound φ N B) : JetBound φ n B :=
  fun j hj => h j (hj.trans hn)

theorem iterate (hw : Smooth w) (z : ℂ) (φ : Test) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    iteratedDeriv (j+1) (flip w z φ) s = iteratedDeriv j (flip (d w) z φ) s +
      iteratedDeriv j (flip (b w) z (diff φ)) s := by
  have hle : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_succ',(chain hw z φ hs).iteratedDeriv_eq j]
  exact iteratedDeriv_add ((smooth (smoothD hw) z φ).of_le hle).contDiffAt
    ((smooth (smoothB hw) z (diff φ)).of_le hle).contDiffAt

theorem uniform (hc : IsCompact K) (hp : K ⊆ axis) (hz : IsCompact Z)
    (N : ℕ) (hw : Smooth w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Z, ∀ φ : Test, tsupport φ ⊆ K →
      ∀ B, 0 ≤ B → JetBound φ N B → JetBound (flip w z φ) N (C*B) := by
  have one (w : Weight) (hw : Smooth w) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Z, ∀ s ∈ invSet K, ‖w z s‖ ≤ C := by
    have hcon : ContinuousOn (Function.uncurry w) (Z ×ˢ invSet K) :=
      fun p ht => (hw p.1 p.2 (positive hp ht.2)).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := (hz.prod (compact hc hp)).exists_bound_of_continuousOn hcon
    exact ⟨max 0 C,le_max_left _ _,fun z hz s hs =>
      (hC (z,s) ⟨hz,hs⟩).trans (le_max_right _ _)⟩
  have zero (φ : Test) (hφ : tsupport φ ⊆ K) (w : Weight) (z : ℂ)
      {s : ℝ} (hs : s ∉ invSet K) (j : ℕ) : iteratedDeriv j (flip w z φ) s = 0 := by
    have ht : s ∉ tsupport (flip w z φ) :=
      fun h => hs (image_mono hφ (support w z φ h))
    have hu := WeakParts.vanish_all (notMem_tsupport_iff_eventuallyEq.mp ht)
      (fun _ => 1) j
    simpa only [one_mul,Pi.zero_apply] using hu.self_of_nhds
  induction N generalizing w with
  | zero =>
    obtain ⟨C,hC,hu⟩ := one w hw
    refine ⟨C,hC,fun z hz φ hp' B hB hj i hi s => ?_⟩
    by_cases hs : s ∈ invSet K
    · have hb := hj 0 (by omega) (s⁻¹)
      rw [Nat.eq_zero_of_le_zero hi,iteratedDeriv_zero,InversionTest.flip,norm_mul]
      rw [iteratedDeriv_zero] at hb
      exact mul_le_mul (hu z hz s hs) hb (norm_nonneg _) hC
    · rw [zero φ hp' w z hs,norm_zero]
      exact mul_nonneg hC hB
  | succ n ih =>
    obtain ⟨C,hC,hu⟩ := ih (smoothD hw)
    obtain ⟨D,hD,hv⟩ := ih (smoothB hw)
    obtain ⟨E,hE,he⟩ := one w hw
    refine ⟨C+D+E,by positivity,fun z hz φ hp' B hB hj i hi s => ?_⟩
    by_cases hs : s ∈ invSet K
    · cases i with
      | zero =>
        have hb := hj 0 (by omega) (s⁻¹)
        rw [iteratedDeriv_zero,InversionTest.flip,norm_mul]
        rw [iteratedDeriv_zero] at hb
        exact mul_le_mul ((he z hz s hs).trans (by linarith)) hb (norm_nonneg _) (by positivity)
      | succ j =>
        rw [iterate hw z φ (positive hp hs)]
        refine (norm_add_le _ _).trans ?_
        have ha := hu z hz φ hp' B hB (mono (Nat.le_succ n) hj) j (by omega) s
        have hb := hv z hz (diff φ) ((sub φ).trans hp') B hB (down hj) j (by omega) s
        exact (add_le_add ha hb).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hB)
    · rw [zero φ hp' w z hs,norm_zero]
      positivity

end Cue.InversionJets
