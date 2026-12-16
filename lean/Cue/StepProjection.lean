import Cue.StepSystem
import Cue.StepAlgebra

/-! The non-resonant shift on each branch, first for classical derivatives. -/
noncomputable section
namespace Cue.StepProjection
open StepTable StepRows StepSystem StepSymbol EdgeFactors StepJet StepAlgebra
open StepRate StepPoly ResidueParameter EdgeResidue
open scoped ContDiff Topology

variable {k : ℂ} {c l : Table} {i : Bool}

theorem right (f : Face) (hc : Smooth c) (hl : Smooth l)
    (hy : ∀ n, iteratedDeriv n
      (fun x => stage k c true 8 (some f) x - left l k i (some f) x) 0 = 0) :
    (128:ℂ)⁻¹ * val k (c (some f) 0) (deriv (c (some f)) 0) (J (c (some f)))
      (target f (Q f)) = phase i f * (9 * d k * l (some f) 0) := by
  have hq := StepRows.matching (f:=f) (c:=c) k true 8 (by decide) (known (hc (some f)))
  have hm : ContDiff ℝ ∞ (m k) := StepRows.regular _ _
  have hu (g : Face) : ContDiff ℝ ∞ (fun x => (9:ℂ)*m k x*l (some g) x) :=
    (contDiff_const.mul hm).mul (hl _)
  have hm0 : m k 0 = d k := by simp [m,StepPoly.at_zero]
  cases f with
  | triple =>
    have hv := known (left_smooth hl k i (some .triple))
    have H := (StepJet.vanish_eq hq hv hy).1
    simpa only [StepSystem.left,depth,pow_zero,one_mul,hm0,phase] using H
  | radial =>
    have hv := ((StepJet.C (τ i:ℂ)).mul StepJet.id).mul (known (hu .radial))
    simp only [StepSystem.left,depth,pow_one] at hy
    have H := (StepJet.vanish_eq hq hv hy).2.1
    simpa only [hm0,phase,mul_zero,zero_add,mul_one,zero_mul,add_zero] using H
  | pair =>
    have hv := (StepJet.C (τ i:ℂ)).mul StepJet.id
    have hw := (hv.mul hv).mul (known (hu .pair))
    simp only [StepSystem.left,depth,pow_two] at hy
    have H := (StepJet.vanish_eq hq hw hy).2.2
    cases i <;> simpa [hm0,phase,τ,ResiduePhysical.sign] using H

theorem classical_shift (h : k ∈ domain) (h' : k-1 ∈ domain)
    (hk : 4 < k.re) (i : Bool) (f : Face) :
    den f k * amplitude i f (k-1) = num i f k * amplitude i f k := by
  obtain ⟨c,hc,ha,he⟩ := StepRaw.original h i
  obtain ⟨l,hl,ha',he'⟩ := StepRaw.original h' i
  have hp := StepRows.matching (f:=f) (c:=c) k false 8 (by decide) (known (hc (some f)))
  have hh := StepJet.vanish_eq hp (StepJet.C 0) (fun n => by
    simpa using StepSystem.main h hk hc he f n)
  rw [← ha,← ha']
  exact transfer hk i f _ ((mul_eq_zero.mp hh.2.1).resolve_left (by norm_num))
    ((mul_eq_zero.mp hh.2.2).resolve_left (by norm_num))
    (right f hc hl (StepSystem.lower h hk hc he hl he' f))

end Cue.StepProjection
