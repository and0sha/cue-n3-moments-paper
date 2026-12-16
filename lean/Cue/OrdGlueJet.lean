import Cue.OrdBoundary
import Cue.BasisPhysical

/-! # The ordinary block of the Frobenius basis

Changing the inward ray parameter to the signed radial displacement
transforms the first three coefficients by the signs +, −, +.
The matrix from these coordinates to two-jets is triangular. -/
noncomputable section
namespace Cue.OrdGlueJet
open BasisRoots BasisModes BasisPhysical ResiduePhysical
open scoped ContDiff

variable {c : Family} {l r : Fin 6 → ℂ}

def part (c : Family) (v : Fin 6 → ℂ) (t : ℝ) :=
  c 0 t*v 0 + (t:ℂ)*c 1 t*v 1 + (t:ℂ)^2*c 2 t*v 2

def flip (v : Fin 6 → ℂ) (j : Fin 6) := if j = 1 then -v j else v j

theorem inward (h : Normalized c) (l : Fin 6 → ℂ) :
    (fun t => (pack h (sign true) l).F₀ (-t)) = part c (flip l) := by
  funext t
  simp [pack,sign,part,flip]

theorem outward (h : Normalized c) (r : Fin 6 → ℂ) :
    (pack h (sign false) r).F₀ = part c r := by
  funext t
  simp [pack,sign,part]

theorem component (h : Normalized c) (v : Fin 6 → ℂ) (j : ℕ) :
    iteratedDeriv j (part c v) 0 =
      iteratedDeriv j (c 0) 0 * v 0 +
      iteratedDeriv j (fun t : ℝ => (t:ℂ)*c 1 t) 0 * v 1 +
      iteratedDeriv j (fun t : ℝ => (t:ℂ)^2*c 2 t) 0 * v 2 := by
  have hm : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have a : ContDiffAt ℝ j (fun t => c 0 t * v 0) 0 :=
    ((h.1 0).contDiffAt.of_le hm).mul contDiffAt_const
  have b : ContDiffAt ℝ j (fun t : ℝ => (t:ℂ)*c 1 t*v 1) 0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.mul ((h.1 1).contDiffAt.of_le hm)).mul contDiffAt_const
  have d : ContDiffAt ℝ j (fun t : ℝ => (t:ℂ)^2*c 2 t*v 2) 0 :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.pow 2).mul
      ((h.1 2).contDiffAt.of_le hm)).mul contDiffAt_const
  unfold part
  rw [iteratedDeriv_fun_add (a.add b) d,iteratedDeriv_fun_add a b]
  simp only [iteratedDeriv_mul_const_field]

theorem triangular (h : Normalized c)
    (he : ∀ j : ℕ, j < 3 → iteratedDeriv j (part c l) 0 = iteratedDeriv j (part c r) 0) :
    l 0 = r 0 ∧ l 1 = r 1 ∧ l 2 = r 2 := by
  have hz : l 0 = r 0 := by simpa [part,h.2.1] using he 0 (by decide)
  have one : iteratedDeriv 1 (fun t : ℝ => (t:ℂ)*c 1 t) 0 = 1 := by
    simpa [h.2.1] using OrdBoundary.pow_jet (a := 0) (h.1 1) (le_refl 1)
  have zero : iteratedDeriv 1 (fun t : ℝ => (t:ℂ)^2*c 2 t) 0 = 0 := by
    simpa using OrdBoundary.pow_jet (a := 0) (h.1 2) (by decide : 1 ≤ 2)
  have two : iteratedDeriv 2 (fun t : ℝ => (t:ℂ)^2*c 2 t) 0 = 2 := by
    simpa [h.2.1,Nat.factorial] using OrdBoundary.pow_jet (a := 0) (h.1 2) (le_refl 2)
  have ho : l 1 = r 1 := by simpa [component h,one,zero,hz] using he 1 (by decide)
  exact ⟨hz,ho,by simpa [component h,two,hz,ho] using he 2 (by decide)⟩

theorem identify (h : Normalized c)
    (he : ∀ j : ℕ, j < 3 → iteratedDeriv j (pack h (sign true) l).F₀ 0 =
      (-1:ℂ)^j * iteratedDeriv j (pack h (sign false) r).F₀ 0) :
    l 0 = r 0 ∧ l 1 = -r 1 ∧ l 2 = r 2 := by
  have ha : ∀ j : ℕ, j < 3 → iteratedDeriv j (part c (flip l)) 0 =
      iteratedDeriv j (part c r) 0 := by
    intro j hj
    rw [← inward h l,← outward h r,iteratedDeriv_comp_neg,neg_zero,he _ hj,
      Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
      ← mul_assoc,← mul_pow]
    simp
  simpa [flip,neg_eq_iff_eq_neg] using triangular h ha

end Cue.OrdGlueJet
