import Cue.SeriesSeed
import Cue.SeriesFactor
import Cue.SeriesStrip
import Cue.SeriesTaylor

/-! # Matching the first three ordinary Mellin poles

The common shifted denominator may vanish to order 1, 2 or 3. In the
smooth half-plane a single Taylor polynomial controls both rays. Continue
the vanishing lower numerator jets and the signed equality of the first
surviving jets, **before** dividing back by the common denominator.
This avoids assuming that the continued poles are simple. -/
noncomputable section
namespace Cue.SeriesMatch
open Filter ResiduePhysical EdgeResidue Endpoint ResidueWindow ResidueParameter
open scoped Topology

variable {k : ℂ} {j m : ℕ}

def jet (i : Bool) (j m : ℕ) (k : ℂ) :=
  Laurent.coeff (-↑j) m (numerator i (j+1) k)

theorem one (j : ℕ) : (-(j:ℂ)).re + ((j+1:ℕ):ℝ) = 1 := by simp

theorem positive (j : ℕ) : 0 < (-(j:ℂ)).re + ((j+1:ℕ):ℝ) := by rw [one];norm_num

theorem analytic (i : Bool) (j m : ℕ) : AnalyticOnNhd ℂ (jet i j m) (region (-1)) :=
  fun _ hz => SeriesTaylor.analytic i hz (one j) m

theorem seed (hk : 3 < k.re) (hj : j < 3) :
    ∃ c, ∀ i : Bool, ∀ m ≤ j, jet i j m k =
      if m = j then (sign i:ℂ)^j * c else 0 := by
  have hk' : -1 < k.re := by linarith
  obtain ⟨d,hd⟩ := SeriesSeed.seed hk hj
  obtain ⟨E,hE,he⟩ := SeriesFactor.factor k hj
  refine ⟨E (-↑j)*d,fun i => ?_⟩
  obtain ⟨G,hG,hg,hF⟩ := hd i
  have hh : ∀ᶠ w in 𝓝[≠] (-(j:ℂ)), numerator i (j+1) k w = (w - (-↑j))^j * (E * G) w := by
    filter_upwards [SeriesFactor.formula i hk' (positive j),hF] with w hw hw'
    change numerator i (j+1) k w = SeriesFactor.Dk k j w * EdgeMellin.transform i k w at hw
    rw [hw,he,pow_succ,Pi.mul_apply,hw']
    ring
  intro m hm
  have hs := SeriesStrip.forward (numerator_w i hk' (positive j)) (hE.mul hG) hh m hm
  rw [Pi.mul_apply,hg,mul_left_comm (E (-↑j))] at hs
  exact hs

theorem propagate {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (region (-1)))
    (hg : AnalyticOnNhd ℂ g (region (-1))) (he : ∀ z : ℂ, 3 < z.re → f z = g z)
    (hk : -1 < k.re) : f k = g k := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg (connected_region (-1))
    (show 4 ∈ region (-1) by norm_num [region]) ?_ hk
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 3 < (4:ℂ).re by norm_num)] with z hz
  exact he z hz

theorem vanishes (i : Bool) (hk : -1 < k.re) (hj : j < 3) (hm : m < j) :
    jet i j m k = 0 := by
  refine propagate (g := fun _ => 0) (analytic i j m) (fun _ _ => analyticAt_const) ?_ hk
  intro z hz
  obtain ⟨_,he⟩ := seed hz hj
  simpa only [if_neg hm.ne] using he i m hm.le

theorem signed (i : Bool) (hk : -1 < k.re) (hj : j < 3) :
    jet i j j k = (sign i:ℂ)^j * jet false j j k := by
  refine propagate (g := fun z => (sign i:ℂ)^j * jet false j j z)
    (analytic i j j) (fun z hz => analyticAt_const.mul (analytic false j j z hz)) ?_ hk
  intro z hz
  obtain ⟨d,he⟩ := seed hz hj
  simp [he i j le_rfl, he false j le_rfl,sign]

/-- Both ordinary poles are at most simple. Their residues come from a
single Taylor coefficient, with the sign of the local coordinate. -/
theorem matching (hk : k ∈ domain) (hj : j < 3) :
    ∃ c, ∀ i : Bool, HasResidue (EdgeMellin.transform i k) (-↑j) ((sign i:ℂ)^j * c) := by
  obtain ⟨H,hH,he⟩ := SeriesFactor.clears hk hj
  refine ⟨H (-↑j) * jet false j j k, fun i => ?_⟩
  obtain ⟨G,hG,hp,hg⟩ := SeriesStrip.backward (numerator_w i hk.1 (positive j))
    (j := j) (fun _ hm => vanishes i hk.1 hj hm)
  refine ⟨_,hH.mul hG,?_,?_⟩
  · change H (-↑j) * G (-↑j) = _
    change G (-↑j) = jet i j j k at hp
    rw [hp,signed i hk.1 hj,mul_left_comm]
  filter_upwards [SeriesFactor.formula i hk.1 (positive j),mem_nhdsWithin_of_mem_nhds he,
    self_mem_nhdsWithin] with w hw hw' hn
  change numerator i (j+1) k w = SeriesFactor.Dk k j w * EdgeMellin.transform i k w at hw
  apply mul_left_cancel₀ (pow_ne_zero j (sub_ne_zero.mpr (show w ≠ -(j:ℂ) from hn)))
  rw [Pi.mul_apply,mul_left_comm _ (H w),← hg,hw,← mul_assoc,hw',pow_succ,mul_assoc]

end Cue.SeriesMatch
