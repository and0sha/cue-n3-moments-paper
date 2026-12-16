import Cue.InnerCorner
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A concrete partition for the scaled inner cone

The radial multiplier is one on radius ≤ 3 and vanishes on radius ≥ 4.
The complement, including the intervening annulus, is left to the
regular part. No existence assumption on the multiplier is needed.
-/
noncomputable section
namespace Cue.InnerCutoff

open InnerParameters InnerExpansion InnerFactor InnerMajorant InnerHolomorphic InnerAnalytic
open Set Filter MeasureTheory Mellin ConeMajorant ConeInner
open scoped Topology ContDiff

def χ (z : Z) : ℂ := Real.smoothTransition ((16 - (z.1^2+z.2^2))/7)

theorem smooth : ContDiff ℝ ∞ χ := by
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun z : Z => (16 - (z.1^2+z.2^2))/7) by fun_prop))

theorem one {z : Z} (h : z.1^2+z.2^2 ≤ 3^2) : χ z = 1 := by
  rw [χ, Real.smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one]

theorem zero {z : Z} (h : 4^2 ≤ z.1^2+z.2^2) : χ z = 0 := by
  rw [χ, Real.smoothTransition.zero_of_nonpos (by linarith),Complex.ofReal_zero]

def cutoff : Cutoff where
  val := χ
  cont := smooth.continuous
  bound z := by
    rw [χ,Complex.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  support y t hy h := ⟨hy,le_of_not_gt fun he => h (zero (z := (y,t)) he.le)⟩

def localize (H : Weight) : Weight := fun x => χ x.2.2.2 * H x

theorem smooth_localize {H : Weight} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (localize H) :=
  (smooth.comp contDiff_snd.snd.snd).mul hH

theorem support (H : Weight) (p : Param) : Supported (envelope (localize H) p) := by
  intro q b _ z hz hh
  exact cutoff.support z.1 z.2 hz (fun he => hh (show χ z * H (p,q,b,z) = 0 by
    rw [show χ z = 0 from he,zero_mul]))

def bare : Weight := localize (fun _ => 1)

theorem smooth_bare : ContDiff ℝ ∞ bare := smooth_localize contDiff_const

theorem identity (σ q : ℝ) (p : Param) (b z : Z) :
    raw (envelope bare p) σ p.1 p.2 q b z =
      kernel cutoff p.1 p.2 σ b.1 b.2 q 1 z := by
  simp only [raw,envelope,bare,localize,kernel,cutoff,one_mul,mul_one,mul_comm]

variable {σ : ℝ} {K : Set Param} {V : Set ℂ} {P : ℂ → Param}

theorem expansion (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ p ∈ K, ∀ b ∈ params,
      let f := kernel cutoff p.1 p.2 σ b.1 b.2 q 1
      Integrable f halfPlane ∧ ‖(∫ z, f z ∂halfPlane) -
        ∑ j ∈ Finset.range N, (q:ℂ)^j * coeff bare σ b j p‖ ≤ C*q^N := by
  obtain ⟨C,hC,h⟩ := InnerUniform.absolute smooth_bare (fun p _ => support _ p) hs hK hd N
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with q hq
  intro p hp b hb f
  have he : f = raw (envelope bare p) σ p.1 p.2 q b := funext fun z => (identity σ q p b z).symm
  rw [he]
  exact ⟨(hq p hp b hb).1,(hq p hp b hb).2.2.2⟩

theorem leading {b : Z} (hb : b ∈ params) (hf : b.1=0 ∨ b.2=0) (σ : ℝ) (p : Param) :
    coeff bare σ b 0 p =
      ∫ z, χ z * scaledKernel p.1 p.2 6 (fun x => 1 + σ*x) z ∂halfPlane := by
  rw [coeff,bare,InnerExpansion.face (support (fun _ => 1) p) hb hf]
  simp only [envelope,localize,mul_one]

theorem coefficients (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    {b : Z} (hb : b ∈ params) (j : ℕ) :
    AnalyticOnNhd ℂ (fun w => coeff bare σ b j (P w)) V :=
  analytic_coeff smooth_bare (fun p _ => support _ p) hs hK hd ho hi hp
    (fun x => differentiableOn_const (χ x.2.2 * 1)) hb j

theorem corner (hs : σ = 1 ∨ σ = -1) (hK : IsCompact K) (hd : K ⊆ Domain)
    (ho : IsOpen V) (hi : MapsTo P V K) (hp : DifferentiableOn ℂ P V)
    {N : ℕ} (hN : 0 < N) :
    ∀ᶠ L : ℝ in 𝓝[>] 0,
      (∀ p ∈ K, IntegrableOn (InnerCorner.weighted bare σ N p) (Outer.corner L)) ∧
      AnalyticOnNhd ℂ (fun w => ∫ b in Outer.corner L, InnerCorner.weighted bare σ N (P w) b) V :=
  InnerCorner.integrate smooth_bare (fun p _ => support _ p) hs hK hd ho hi hp
    (fun x => differentiableOn_const (χ x.2.2 * 1)) hN

end Cue.InnerCutoff
