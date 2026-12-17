import Cue.AnglePoles
import Cue.WeylAE

/-! # The canonical interior continuation and its smooth local representatives -/
noncomputable section
namespace Cue.AnglePhysical
open Torus AngleSmooth AngleCubic AngleShift AngleEntire AngleRecover AngleJet AnglePoles
open MeasureTheory Filter Set
open scoped ContDiff Topology

def normFactor : ℂ := (6 * (2 * (Real.pi : ℂ))^3)⁻¹

def ray (k : ℂ) (r : ℝ) := normFactor * E (fun _ => r) mass k 0
def main (k : ℂ) (s : ℝ) := ray k (Real.sqrt s)
def actual (k : ℂ) (s : ℝ) := (scale k ^2)⁻¹ * main k s

def inside (s : ℝ) := 0 < s ∧ s < 1 ∧ s ≠ 1/9

variable {R : ℝ → ℝ} {k : ℂ} {s r : ℝ}

theorem constant (hr : Safe r) : Path (fun _ => r) := ⟨contDiff_const,fun _ => hr⟩

theorem interior (hs : 0 ≤ s) (hs' : s < 1) (he : s ≠ 1/9) :
    Safe (Real.sqrt s) := by
  unfold Safe
  rw [Real.sq_sqrt hs]
  refine ⟨hs',?_⟩
  intro h
  apply he
  linarith

theorem safe (hs : inside s) : Safe (Real.sqrt s) := interior hs.1.le hs.2.1 hs.2.2

theorem opened : IsOpen {s | inside s} :=
  (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))

theorem path_eq (h : Path R) (k : ℂ) (t : ℝ) :
    ray k (R t) = normFactor * E R mass k t := by
  unfold ray
  congr 1
  have h₁ := constant (h.safe t)
  have hf := hol h₁ mass_nice 0
  have hg := hol h mass_nice t
  have he : (fun z => E (fun _ => R t) mass z 0) = fun z => E R mass z t := by
    have ha : AnalyticOnNhd ℂ (fun z => E (fun _ => R t) mass z 0) Set.univ :=
      fun z _ => hf.analyticAt z
    funext u
    apply ha.eqOn_of_preconnected_of_eventuallyEq (g := fun z => E R mass z t)
      (fun z _ => hg.analyticAt z) isPreconnected_univ (Set.mem_univ (1:ℂ)) _ (Set.mem_univ u)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < (1:ℂ).re by norm_num)] with z hz
    rw [positive h₁ mass_nice hz,positive h mass_nice hz]
    simp only [moment,pair,integrate,AnglePower.value,physical,mass]
  exact congrFun he k

theorem ray_reg (h : Path R) (k : ℂ) (n : ℕ) :
    Reg n (fun z t => ray z (R t)) k := by
  simp_rw [path_eq h]
  exact (AngleEntire.reg h mass_nice k n).mul analyticAt_const

theorem sqrt_path (hs : inside s) : ∃ R, Path R ∧ R =ᶠ[𝓝 s] Real.sqrt := by
  obtain ⟨R,hR,hi,he⟩ := restrict_id (opened.mem_nhds hs)
  refine ⟨Real.sqrt ∘ R,⟨hR.sqrt (fun t => (hi t).1.ne'),fun t => safe (hi t)⟩,?_⟩
  exact he.mono fun t ht => congrArg Real.sqrt ht

theorem original (hr : Safe (Real.sqrt s)) (hk : -1 < k.re) :
    actual k s = Physical.original k s := by
  have h := AngleRecover.agree (constant hr) mass_nice hk
  unfold actual main ray
  rw [mul_left_comm,← continued, h]
  simp only [Physical.original,moment,pair,integrate,AnglePower.value,physical,
    Physical.deriv_norm,mass,normFactor]

theorem integrable (hr : Safe (Real.sqrt s)) (hk : -1 < k.re) :
    IntegrableOn (fun a => (WeylAE.B s a:ℂ)^k * WeylAE.D a) cube := by
  have h := AngleRecover.weight (constant hr) mass_nice hk 0
  simpa only [AngleRecover.base,physical,mass,WeylAE.D,WeylAE.B,Physical.deriv_norm] using h

theorem holomorphic (hr : Safe (Real.sqrt s)) (hk : -1 < k.re) :
    AnalyticAt ℂ (fun z => Physical.original z s) k := by
  have hi : AnalyticAt ℂ (fun z => actual z s) k :=
    (((analytic k).pow 2).inv (pow_ne_zero _ (nz hk))).mul
      (analyticAt_const.mul ((hol (constant hr) mass_nice 0).analyticAt k))
  exact hi.congr (show ∀ᶠ z in 𝓝 k, actual z s = Physical.original z s by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with z hz
    exact original hr hz)

theorem good (hs : 0 ≤ s) (hs' : s < 1) (he : s ≠ 1/9) : WeylAE.Good s :=
  fun _ hk => ⟨integrable (interior hs hs' he) hk,holomorphic (interior hs hs' he) hk⟩

end Cue.AnglePhysical
