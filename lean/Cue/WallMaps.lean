import Cue.WallDensities
import Cue.MellinWall

/-! # From two explicit chart integrals to the Mellin comparison
All cutoffs and all variables in the angular integrals are fixed here.
Only the Mellin analysis of the two resulting singular terms is required. -/
noncomputable section
namespace Cue.WallMaps
open MeasureTheory Filter Set Torus Physical WallSmooth WallCenter WallResidual WallJoined
open ResidueParameter ResiduePhysical Mellin Complex
open scoped Topology Real

def tripleIntegral (h : ℝ) (k : ℂ) (s : ℝ) :=
  normFactor * ∫ p : ℝ × ℝ × ℝ, WallDensities.triple h k s p.1 p.2.1 p.2.2

def pairIntegral (h : ℝ) (k : ℂ) (s : ℝ) :=
  normFactor * ∫ γ in arc, ∫ Q in Ioi 0, ∫ z, WallDensities.pair h k s γ Q z

def T (r h : ℝ) (i : Bool) (k : ℂ) (t : ℝ) :=
  cut r t * WeylCutoff.χ t * tripleIntegral h k (WallResidual.side i t)

def P (r h : ℝ) (i : Bool) (k : ℂ) (t : ℝ) :=
  cut r t * WeylCutoff.χ t * pairIntegral h k (WallResidual.side i t)

variable {r h δ b s : ℝ} {k A : ℂ} {i : Bool}

theorem triple_integral (h : ℝ) (hi : IntegrableOn (weight k s) cube) :
    moment (WallCut.triple h) k s = tripleIntegral h k s := by
  rw [(WallCayley.triple_change h hi).2,tripleIntegral]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p => WallDensities.triple_eq h k s p.1 p.2.1 p.2.2

theorem pair_integral (hh : 0 < h) (hi : IntegrableOn (weight k s) cube) :
    moment (WallCut.pair h) k s = pairIntegral h k s := by
  rw [(WallPair.pair_change h hi).2.2,pairIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards with γ
  unfold WallPair.integral
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Q hQ
  exact integral_congr_ae (Eventually.of_forall fun z => WallDensities.pair_eq hh hQ k s γ z)

theorem coordinates (i : Bool) (r : ℝ) (hh : 0 < h) (hk : -1 < k.re) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      sector r i (WallCut.triple h) k t = T r h i k t ∧
      sector r i (WallCut.pair h) k t = P r h i k t := by
  filter_upwards [ae_restrict_of_ae (WallPhysical.almost_good i),
    ae_restrict_mem measurableSet_Ioi] with t ht ht'
  by_cases hc : 1/2 ≤ t
  · simp [sector,T,P,WeylCutoff.away hc]
  have hs : 0 < 1 + ResiduePhysical.sign i * t := by
    have ht'' : 0 < t := ht'
    cases i <;> norm_num [ResiduePhysical.sign] <;> linarith
  have hi : IntegrableOn (weight k (WallResidual.side i t)) cube := (ht hs k hk).1
  simp only [sector,T,P,triple_integral h hi,pair_integral hh hi,and_self]

theorem physical_identity (hv : Valid δ r h) (hh : 0 < h) (hk : -1 < k.re) (i : Bool) :
    physical i WeylCutoff.χ k =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => (T r h i k t + 3*P r h i k t) +
        (Frobenius.mode 0 (ordinary δ r h i k) t + outside r i k t) := by
  filter_upwards [split hv hk i,coordinates i r hh hk] with t he hc
  rw [he,singular,hc.1,hc.2]

open ResidueNormalized ResidueSequence

theorem chart_mellin {w : ℂ} (i : Bool) (r : ℝ) (hh : 0 < h) (hk : -1 < k.re)
    (hw : 0 < w.re) :
    HasMellin (T r h i k) w (mellin (sector r i (WallCut.triple h) k) w) ∧
    HasMellin (P r h i k) w (mellin (sector r i (WallCut.pair h) k) w) := by
  have move {f g : ℝ → ℂ} (hi : MellinConvergent f w)
      (he : f =ᵐ[volume.restrict (Ioi (0:ℝ))] g) : HasMellin g w (mellin f w) := by
    have hu : (fun t : ℝ => (t:ℂ)^(w-1) • f t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        fun t => (t:ℂ)^(w-1) • g t :=
      he.mono fun t ht => congrArg ((t:ℂ)^(w-1) • ·) ht
    exact ⟨hi.congr hu,integral_congr_ae hu.symm⟩
  exact ⟨move (MellinWall.sector_integral i r (WallCut.smooth_triple h).continuous hk hw).1
      ((coordinates i r hh hk).mono fun _ ht => ht.1),
    move (MellinWall.sector_integral i r (WallCut.smooth_pair h).continuous hk hw).1
      ((coordinates i r hh hk).mono fun _ ht => ht.2)⟩

/-- The discrepancy on the open strip. Its two Mellin integrals are
absolutely convergent, by chart_mellin. -/
def discrepancy (r h : ℝ) (i : Bool) (k A w : ℂ) :=
  mellin (T r h i k) w + 3 * mellin (P r h i k) w -
    (tripleModel h i k A w + 3 * pairModel h i k w)

/-- A fixed continuation, with no free function of w. -/
def continued (δ r h : ℝ) (i : Bool) (k A w : ℂ) :=
  EdgeMellin.transform i k w - WallResidual.error δ r h i k w -
    model (profiles k A (WallCut.ψ h)) k i w

theorem agreement {w : ℂ} (hv : Valid δ r h) (hh : 0 < h) (hk : -1 < k.re)
    (i : Bool) (A : ℂ) (hw : 0 < w.re) (hu : w.re < -2*k.re-1) :
    discrepancy r h i k A w = continued δ r h i k A w := by
  obtain ⟨ht,hp⟩ := chart_mellin i r hh hk hw
  rw [discrepancy,ht.2,hp.2,WallJoined.join,raw_eq _ i hk hw hu,continued,
    MellinWall.decomposition hv i hk hw,add_sub_cancel_right]

def Class (δ r h : ℝ) (k A : ℂ) (b : ℝ) :=
  ∀ i : Bool, ∀ p ∈ ResidueAvoid.window k b,
    ResidueOuter.Local k p (continued δ r h i k A)

theorem patch (hv : Valid δ r h) (hk : -1 < k.re) (hk' : k.re < -1/2)
    (hc : Class δ r h k A b) (i : Bool) :
    Nonempty (WeylCutoff.Patch i k A (WallCut.ψ h) b) := by
  let z : ℝ := (-2*k.re-1)/2
  have hl : 0 < z := by unfold z;linarith
  have hu : z < -2*k.re-1 := by unfold z;linarith
  refine ⟨⟨fun w => continued δ r h i k A w + WallResidual.error δ r h i k w,
    fun p hp => .add (hc i p hp) (local_error hv.1 hk δ h i b p hp),z,hl,hu,?_⟩⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] z) (𝓝[≠] (z:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      ((Complex.continuous_ofReal.tendsto z).mono_left nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_injective.ne (show t < z from ht).ne
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with t ht hp
  have lt : t < z := ht
  refine ⟨lt,?_⟩
  have hp' : 0 < (t:ℂ).re := hp
  rw [(MellinWall.full i hk hp').2,continued,raw_eq _ i hk hp' (lt.trans hu)]
  ring

theorem residues (hv : Valid δ r h) (hk : k ∈ domain) (hk' : k.re < -1/2)
    (hb : b < (Cone.w₄ k).re) (hc : Class δ r h k A b) :
    ∃ z y G H a c d e,
      ResidueContinuation.Physical true WeylCutoff.χ k b z G A a c ∧
      ResidueContinuation.Physical false WeylCutoff.χ k b y H A d e ∧
      d ≠ 0 ∧ e ≠ 0 ∧ a / d = 2 * cos (π * k) ∧ c / e = -cot (π * k) :=
  WeylCutoff.residues hk (WallCut.smooth_ψ h).continuous (WallCut.even h) hb
    (patch hv hk.1 hk' hc true).some (patch hv hk.1 hk' hc false).some

theorem meromorphic (hr : 0 < r) (hk : -1 < k.re) (δ h : ℝ) (i : Bool) (A : ℂ) :
    Meromorphic (continued δ r h i k A) := by
  have hj : Meromorphic (fun w => Models.J i w k) := by
    cases i
    · exact (split_meromorphic k).1
    · exact (split_meromorphic k).2
  intro w
  have ho := (outer hr hk i (w.re-1)).analytic
    (show w ∈ ResidueWindow.region (w.re-1) by change w.re-1 < w.re;linarith)
  have he := (Endpoint.ac_meromorphic (smooth_ordinary δ r h i k) w).add ho.meromorphicAt
  exact ((EdgeMellin.meromorphic i hk w).sub he).sub
    ((Strip.scaled k (profiles k A (WallCut.ψ h))).model_meromorphic k hj w)

end Cue.WallMaps
