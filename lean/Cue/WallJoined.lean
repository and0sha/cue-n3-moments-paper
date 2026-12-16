import Cue.WallResidual

/-! # Joining the two singular sectors in the Mellin comparison
The ordinary sector and the region away from the wall are eliminated.
The remaining local inputs refer separately to one pair and to the
triple chart. In particular the factor three is produced by symmetry. -/
noncomputable section
namespace Cue.WallJoined
open WallCut WallResidual ResiduePhysical ResidueNormalized ResidueSequence
open MeasureTheory Set Filter Complex Endpoint ResidueParameter Cone Mellin
open scoped Topology Real

def pairModel (h : ℝ) (i : Bool) (k w : ℂ) :=
  Strip.H (Models.side i) 1 k w * raw
    (fun _ => K/3 * ∫ t : ℝ in -π..π, (1 - ψ h t)*Chord.chordPower k t) (w - w₂ k)

def tripleModel (h : ℝ) (i : Bool) (k A w : ℂ) :=
  raw (fun _ => A) (w - w₄ k) +
    Strip.H (Models.side i) 6 k w * raw (fun _ => (4:ℂ)^w₃ k * D k * angularFactor k)
      (2*(w-w₃ k)) +
    Strip.H (Models.side i) 1 k w * raw
      (fun _ => K * ∫ a in Ioi 0, ψ h (Cue.Cone.γ a) * Chord.coneDensity k a) (w-w₂ k)

theorem constant (c z : ℂ) : raw (fun _ => c) z = raw (fun _ => 1) z * c := by
  simp only [raw,← intervalIntegral.integral_mul_const,mul_one]

theorem join (h : ℝ) (i : Bool) (k A w : ℂ) :
    tripleModel h i k A w + 3*pairModel h i k w = rawModel (profiles k A (ψ h)) k i w := by
  unfold tripleModel pairModel rawModel
  simp only [profiles,raw,intervalIntegral.integral_mul_const]
  ring

structure Sectors (r h : ℝ) (i : Bool) (k A : ℂ) (b : ℝ) where
  T : ℂ → ℂ
  P : ℂ → ℂ
  tripleTerms : ∀ p ∈ ResidueAvoid.window k b, ResidueOuter.Local k p T
  pairTerms : ∀ p ∈ ResidueAvoid.window k b, ResidueOuter.Local k p P
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2*k.re-1
  samples : ∃ᶠ w in 𝓝[≠] z, w.re < z.re ∧
    HasMellin (sector r i (triple h) k) w (tripleModel h i k A w + T w) ∧
    HasMellin (sector r i (pair h) k) w (pairModel h i k w + P w)

variable {r h δ b : ℝ} {k A : ℂ} {i : Bool}

theorem patch (hv : Valid δ r h) (hk : -1 < k.re)
    (d : Sectors r h i k A b) : Nonempty (WeylCutoff.Patch i k A (ψ h) b) := by
  refine ⟨⟨fun w => d.T w + 3*d.P w + error δ r h i k w,?_,d.z,d.lower,d.upper,?_⟩⟩
  · intro p hp
    exact .add (.add (d.tripleTerms p hp)
      (.mul (.term (.hol analyticAt_const)) (d.pairTerms p hp)))
      (local_error hv.1 hk δ h i b p hp)
  · apply Filter.Frequently.mono (d.samples.and_eventually
      (show ∀ᶠ w in 𝓝[≠] d.z, 0 < w.re from mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_re).mem_nhds d.lower)))
    rintro w ⟨⟨hw,ht,hp⟩,hw'⟩
    refine ⟨hw,?_⟩
    rw [(assemble hv hk hw' ht hp).2,← join]
    ring

theorem residues (hv : Valid δ r h) (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (l : Sectors r h true k A b) (r' : Sectors r h false k A b) :
    ∃ z y G H a c d e,
      ResidueContinuation.Physical true WeylCutoff.χ k b z G A a c ∧
      ResidueContinuation.Physical false WeylCutoff.χ k b y H A d e ∧
      d ≠ 0 ∧ e ≠ 0 ∧ a / d = 2 * cos (π * k) ∧ c / e = -cot (π * k) :=
  WeylCutoff.residues hk (smooth_ψ h).continuous (even h) hb
    (patch hv hk.1 l).some (patch hv hk.1 r').some

end Cue.WallJoined
