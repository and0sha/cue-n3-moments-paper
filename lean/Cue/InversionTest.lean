import Cue.DistributionEquation

/-! # Weighted inversion on test functions

The image of the compact support stays inside the positive axis. All
weights need only be smooth for positive arguments. -/
noncomputable section
namespace Cue.InversionTest
open TopologicalSpace Filter Set DistributionTests DistributionAxis
open scoped Topology ContDiff

abbrev Weight := ℂ → ℝ → ℂ

def Smooth (w : Weight) :=
  ∀ z : ℂ, ∀ s : ℝ, 0 < s → ContDiffAt ℝ ∞ (Function.uncurry w) (z,s)

def flip (w : Weight) (z : ℂ) (f : ℝ → ℂ) (s : ℝ) := w z s * f (s⁻¹)
def invSet (K : Set ℝ) := (fun s => s⁻¹) '' K

variable {w : Weight} {K : Set ℝ} {s : ℝ}

theorem compact (hc : IsCompact K) (hp : K ⊆ axis) : IsCompact (invSet K) :=
  hc.image_of_continuousOn (continuousOn_id.inv₀ (fun t ht => (show 0 < t from hp ht).ne'))

theorem positive (hp : K ⊆ axis) : invSet K ⊆ axis := by
  rintro _ ⟨x,hx,rfl⟩
  change 0 < x⁻¹
  exact inv_pos.mpr (hp hx)

theorem support (w : Weight) (z : ℂ) (φ : Test) :
    tsupport (flip w z φ) ⊆ invSet (tsupport φ) := by
  apply closure_minimal _ (compact φ.hasCompactSupport φ.tsupport_subset).isClosed
  intro t ht
  have hn : φ t⁻¹ ≠ 0 := fun he => ht (mul_eq_zero_of_right _ he)
  exact ⟨t⁻¹,subset_closure (show t⁻¹ ∈ Function.support φ from hn),inv_inv _⟩

theorem smoothAt (hw : Smooth w) (z : ℂ) (hs : 0 < s) : ContDiffAt ℝ ∞ (w z) s :=
  (hw z s hs).comp s (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth (hw : Smooth w) (z : ℂ) (φ : Test) : ContDiff ℝ ∞ (flip w z φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs : 0 < s
  · exact (smoothAt hw z hs).mul (φ.contDiff.contDiffAt.comp s (contDiffAt_id.inv hs.ne'))
  · have hn : s ∉ tsupport (flip w z φ) :=
      fun ht => hs (positive φ.tsupport_subset (support _ _ _ ht))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

def apply (hw : Smooth w) (z : ℂ) (φ : Test) : Test :=
  ⟨flip w z φ,smooth hw z φ,(compact φ.hasCompactSupport φ.tsupport_subset).of_isClosed_subset
    (isClosed_tsupport _) (support w z φ),(support w z φ).trans (positive φ.tsupport_subset)⟩

theorem mapped (hw : Smooth w) (z : ℂ) (φ : Test) (hs : tsupport φ ⊆ K) :
    tsupport (apply hw z φ) ⊆ invSet K :=
  (support _ _ _).trans (image_mono hs)

def d (w : Weight) (z : ℂ) (s : ℝ) :=
  fderiv ℝ (Function.uncurry w) (z,s) (0,1)

def b (w : Weight) (z : ℂ) (s : ℝ) :=
  w z s * ((-(s^2)⁻¹ : ℝ) : ℂ)

theorem smoothD (hw : Smooth w) : Smooth (d w) := by
  intro z s hs
  exact ((hw z s hs).fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_apply
    contDiffAt_const

theorem smoothB (hw : Smooth w) : Smooth (b w) := by
  intro z s hs
  exact (hw z s hs).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (((contDiffAt_snd.pow 2).inv (pow_ne_zero _ hs.ne')).neg))

theorem partialD (hw : Smooth w) (z : ℂ) (hs : 0 < s) : HasDerivAt (w z) (d w z s) s :=
  ((hw z s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))

theorem chain (hw : Smooth w) (z : ℂ) (φ : Test) (hs : 0 < s) :
    deriv (flip w z φ) =ᶠ[𝓝 s] flip (d w) z φ + flip (b w) z (deriv φ) := by
  filter_upwards [lt_mem_nhds hs] with t ht
  have hd := (contDiff_infty_iff_deriv.mp φ.contDiff).1 (t⁻¹)
  have he := ((partialD hw z ht).mul (hd.hasDerivAt.scomp t (hasDerivAt_inv ht.ne'))).deriv
  simpa only [flip,Pi.add_apply,b,Function.comp_def,Complex.real_smul,mul_assoc] using he

end Cue.InversionTest
