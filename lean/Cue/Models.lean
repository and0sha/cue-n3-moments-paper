import Cue.Chord
import Cue.Strip

/-!
# The continued half-plane integrals, normalization and ratios

An affine line through a point of the common convergence strip and a
target (k,w) gives a one-variable continuation all the way to that
target. Uniqueness refers to punctured germs. At a resonance no value
of a divergent integral is inferred by specialization.
-/
noncomputable section
namespace Cue.Models
open Cue.Mellin Cue.Cone Complex Filter MeasureTheory Set
open scoped Topology Real

def J (inside : Bool) (w k : ℂ) :=
  if inside then Jminus Gamma w (p k) else Jplus Gamma w (p k)

def continued (inside : Bool) (c : ℝ) (k w : ℂ) :=
  transverseScale k c * J inside w k

def side (inside : Bool) (y : ℝ) := if inside then 1-y else 1+y

theorem original (inside : Bool) {c : ℝ} (hc : 0 < c) {k w : ℂ}
    (hk : -1 < k.re) (hw : 0 < w.re) (ht : w.re < -2*k.re-1) :
    Integrable (scaledKernel k w c (side inside)) halfPlane ∧
    Strip.H (side inside) c k w = continued inside c k w := by
  cases inside
  · exact (halfPlane_models hk hw ht hc).1
  · exact (halfPlane_models hk hw ht hc).2

theorem along_curve (inside : Bool) {c : ℝ} (hc : 0 < c) {x y : ℂ → ℂ}
    (hx : Differentiable ℂ x) (hy : Differentiable ℂ y) :
    Meromorphic (fun z => continued inside c (x z) (y z)) := by
  have hpow : Differentiable ℂ (fun z => (c:ℂ)^(2*x z + 1)) :=
    fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.mpr hc.ne'))
  have htr : Meromorphic (fun z => transverse (x z)) :=
    beta_meromorphic (f := fun _ => 1/2) (g := fun z => -x z - 1/2) (by fun_prop) (by fun_prop)
  have hp : Differentiable ℂ (fun z => p (x z)) := by unfold p; fun_prop
  have hu : Differentiable ℂ (fun z => 1 - y z - p (x z)) :=
    ((differentiable_const _).sub hy).sub hp
  intro z
  refine (((hpow.analyticAt z).meromorphicAt).mul (htr z)).mul ?_
  cases inside
  · exact beta_meromorphic hy hu z
  · exact (beta_meromorphic hy hp z).add (beta_meromorphic hu hp z)

/-- A common strip point is (-3/4,1/4). The endpoint z = 1 of
the two simultaneous affine paths is arbitrary. -/
def line (x y : ℂ) (z : ℂ) := x + z*(y-x)

theorem line_end (x y : ℂ) : line x y 1 = y := by unfold line; ring

theorem continuation (inside : Bool) {c : ℝ} (hc : 0 < c) (k w : ℂ) :
    let x := line (-3/4) k
    let y := line (1/4) w
    let H := fun z => Strip.H (side inside) c (x z) (y z)
    let G := fun z => continued inside c (x z) (y z)
    Meromorphic G ∧ H =ᶠ[𝓝 0] G ∧
      ∀ F : ℂ → ℂ, Meromorphic F → H =ᶠ[𝓝 0] F → F =ᶠ[𝓝[≠] 1] G := by
  intro x y H G
  have dx : Differentiable ℂ x := by unfold x line; fun_prop
  have dy : Differentiable ℂ y := by unfold y line; fun_prop
  have hm : Meromorphic G := along_curve inside hc dx dy
  have cx := continuous_re.comp dx.continuous
  have cy := continuous_re.comp dy.continuous
  have e₁ : ∀ᶠ z in 𝓝 0, -1 < (x z).re :=
    (isOpen_lt continuous_const cx).mem_nhds (by norm_num [x,line])
  have e₂ : ∀ᶠ z in 𝓝 0, 0 < (y z).re :=
    (isOpen_lt continuous_const cy).mem_nhds (by norm_num [y,line])
  have e₃ : ∀ᶠ z in 𝓝 0, (y z).re < -2*(x z).re-1 :=
    (isOpen_lt cy ((continuous_const.mul cx).sub continuous_const)).mem_nhds
      (by norm_num [x,y,line])
  have he : H =ᶠ[𝓝 0] G := by
    filter_upwards [e₁,e₂,e₃] with z h₁ h₂ h₃
    exact (original inside hc h₁ h₂ h₃).2
  exact ⟨hm, he, fun F hf h => Connection.continue_eq hf hm (h.symm.trans he) 1⟩

def radial (inside : Bool) (k : ℂ) :=
  (1/2 : ℂ) * (4 : ℂ) ^ w₃ k * D k * continued inside 6 k (w₃ k) * angularFactor k

def pair (inside : Bool) (k : ℂ) (χ : ℝ → ℂ) :=
  K * continued inside 1 k (w₂ k) *
    ((∫ t : ℝ in -π..π, (1 - χ t) * Chord.chordPower k t) +
      (∫ a in Ioi 0, χ (Cue.Cone.γ a) * Chord.coneDensity k a))

theorem radial_eq (inside : Bool) (k : ℂ) :
    radial inside k = radialFactor k * J inside (w₃ k) k := by
  simp only [radial, continued, transverseScale, radialFactor, ofReal_ofNat]
  ring

theorem pair_eq (inside : Bool) {k : ℂ} (hk : -1 < k.re) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (he : ∀ x, χ (-x) = χ x) :
    pair inside k χ = pairFactor k * J inside (w₂ k) k := by
  rw [pair, Chord.recombine hk hχ he]
  simp only [pairFactor, continued, transverseScale, ofReal_one, one_cpow]
  ring

/-- Ratios for the scaled models with the actual cutoff integrals.
In particular all remaining normalizing factors cancel, with nonzero
exterior denominators. -/
theorem ratios {k : ℂ} (hk : Nonresonant k) (hs : -1 < k.re) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (he : ∀ x, χ (-x) = χ x) :
    radial false k ≠ 0 ∧ pair false k χ ≠ 0 ∧
    radial true k / radial false k = 2*cos (π*k) ∧
    pair true k χ / pair false k χ = -cot (π*k) := by
  simp only [radial_eq, pair_eq _ hs hχ he]
  exact gammaRatios hk

theorem pair_exterior {k : ℂ} (hs : -1 < k.re) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (he : ∀ x, χ (-x) = χ x) :
    pair false k χ =
      (((2 / 3 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (2 : ℂ) ^ (2 * k + 5) /
        (4 * (π : ℂ) ^ 3) * beta Gamma (k + 5 / 2) (1 / 2) *
        beta Gamma (1 / 2) (-k - 1 / 2) * beta Gamma (3 / 2) (-2 * k - 5 / 2) :=
  (pair_eq false hs hχ he).trans (pairExterior k)

end Cue.Models
