import Cue.CrossNatural
import Cue.CrossParam
import Cue.CrossRows

/-! # Natural parameters on the radial progression
At the resonant parameter itself, the shifted quotient has no pole.
At nearby nonresonant parameters it has at most a simple pole at
the fixed ordinary point. -/
noncomputable section
namespace Cue.CrossCenter
open Complex Filter MeasureTheory Set Cone ResiduePhysical EdgeResidue
open Endpoint Frobenius CrossNatural CrossParam EdgeFactors PrincipalPart Metric
open scoped Topology

variable {i : Bool} {k : ℂ} {j : ℕ} {f : Face} {R : ℝ}

open ResidueWindow in
theorem natural (i : Bool) (n j : ℕ) :
    ∃ c, HasResidue (EdgeMellin.transform i n) (-↑j) c := by
  have hk : -1 < (n:ℂ).re := by rw [Complex.natCast_re];linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : continued 0 (localize i n) =ᶠ[𝓝 1] EdgeMellin.transform i n := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    have hw' : 0 < w.re := hw
    rw [← (mode_mellin (p := 0) (localized i n) (by simpa using hw')).2,
      ← (actual i hk hw').2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [equality i n t ht]
  have hh := continue_on isPreconnected_univ
    (mode_meromorphic 0 (localized i n)).meromorphicOn
    (EdgeMellin.meromorphic i hk).meromorphicOn (mem_univ 1) he (mem_univ (-↑j))
  rw [show continued 0 (localize i n) = ac (localize i n) by funext; simp [continued]] at hh
  exact ⟨_,Connection.congr_residue (residue_nonpos (localized i n) j) hh⟩

theorem formula (hk : -1 < k.re) (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j →
    tailProd f (j+1) k w ≠ 0) (hr : 0 < R) (i : Bool) :
    ∀ᶠ w in 𝓝[≠] (-(j:ℂ)), M i f (j+1) k w = (w-root f k)*EdgeMellin.transform i k w := by
  filter_upwards [SeriesFactor.formula i hk (SeriesMatch.positive j),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),self_mem_nhdsWithin] with w hw hm hn
  rw [M,hw,product f,div_eq_iff (hd _ hm hn)]
  ring

theorem center (hk : -1 < k.re) (hp : root f k = -↑j) (hr : 0 < R)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) k w ≠ 0)
    (hs : ∃ c, HasResidue (EdgeMellin.transform i k) (-↑j) c) :
    Regular (-↑j) (M i f (j+1) k) := by
  obtain ⟨_,g,hg,_,he⟩ := hs
  refine ⟨g,hg,?_⟩
  filter_upwards [formula hk hd hr i,he] with w hw he'
  rw [hw,he',hp]

theorem off (hz : k ∈ ResidueParameter.domain) (hr : 0 < R)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) k w ≠ 0) (i : Bool) :
    Regular (-↑j) (fun w => (w - (-↑j))*M i f (j+1) k w) := by
  obtain ⟨_,hx,_⟩ := BasisMoment.expansion hz i
  obtain ⟨g,hg,_,he⟩ := SeriesMatchAll.residue hz hx j
  refine ⟨fun w => (w-root f k) * g w, (analyticAt_id.sub analyticAt_const).mul hg,?_⟩
  filter_upwards [formula hz.1 hd hr i,he] with w hw he'
  rw [hw,he']
  ring

def diff (i : Bool) (f : Face) (j : ℕ) (k z w : ℂ) :=
  (w - (-↑j)) * ((M i f (j+1) z w - M i f (j+1) k w)/(z-k))

set_option maxHeartbeats 800000 in
theorem regular (hk : Regular (-↑j) (M i f (j+1) k)) {z : ℂ}
    (h : Regular (-↑j) (fun w => (w - (-↑j))*M i f (j+1) z w)) :
    Regular (-↑j) (diff i f j k z) := by
  obtain ⟨g,hg,he⟩ := hk
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨fun w => (a w - (w - (-↑j))*g w)/(z-k),
    by apply AnalyticAt.div_const; exact ha.sub ((analyticAt_id.sub analyticAt_const).mul hg),?_⟩
  filter_upwards [he,hb] with w hw hw'
  rw [diff,← mul_div_assoc,mul_sub,hw',hw]

end Cue.CrossCenter
