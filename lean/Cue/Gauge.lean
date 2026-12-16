import Cue.Certificates
import Cue.Reversal
import Cue.Euler

/-!
# The actual two order-six operators in (3.2)

Specialize the certified integer polynomials to complex k and u (or s).
The resulting identity holds for every analytic input on the inversion
chart. It uses the computed coefficient certificate, including its native
evaluation, and the independent analytic proof of Euler conjugation.
-/

noncomputable section
namespace Cue.Gauge

open Cue.Input Cue.Period Cue.Euler

/-- The operator files contain only k and the last coordinate. -/
def coordinates (κ t : ℂ) : Idx → ℂ :=
  Function.update (fun i => if i = 4 then κ else 0) 5 t

def p (κ : ℂ) (j : ℕ) (t : ℂ) : ℂ :=
  atPoint (coordinates κ t) P[j]!.denote

def q (κ : ℂ) (j : ℕ) (t : ℂ) : ℂ :=
  atPoint (coordinates κ t) Q[j]!.denote

private theorem coord₅ (κ t : ℂ) : coordinates κ t 5 = t := by
  simp [coordinates]

private theorem coord₄ (κ t : ℂ) : coordinates κ t 4 = κ := by
  simp [coordinates]

private theorem reverse_coordinate (κ t : ℂ) :
    Function.update (coordinates κ t) 5 (t⁻¹) = coordinates κ (t⁻¹) := by
  simp [coordinates]

/-- The coefficient identity, after evaluation of the data of both files. -/
theorem coefficients (κ : ℂ) {s : ℂ} (hs : s ≠ 0) (j : Fin 7) :
    q κ j.val s = reversed (p κ) κ j.val s := by
  have hx : coordinates κ s 5 ≠ 0 := by rwa [coord₅]
  have he := eval_gaugeCoeff j (coordinates κ s) hx
    Certificates.degreeBounds.1 Certificates.degree_u
  simp only [coord₅, coord₄, reverse_coordinate] at he
  rw [q, Certificates.gauge j, he]
  simp only [reversed, p, binom, mul_assoc]

private theorem operator_eq {s : ℂ} {f : ℂ → ℂ} (κ : ℂ) (hs : s ≠ 0)
    (hf : AnalyticAt ℂ f s) :
    transformed (p κ) κ f s = original (q κ) f s := by
  rw [transformed_expansion _ _ hf]
  unfold original
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficients κ hs ⟨j, Finset.mem_range.mp hj⟩]

/-- The exact multiplier for the operator files of the article. -/
theorem factor32 (κ : ℂ) {v : ℂ} {f : ℂ → ℂ} (hv : v ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f v⁻¹) :
    original (p κ) (gauge κ f) v =
      (9 : ℂ)^(-κ) * v^(2*κ+11) * original (q κ) f v⁻¹ := by
  rw [operator_factor _ _ hv hf, operator_eq κ (inv_ne_zero (Complex.slitPlane_ne_zero hv)) hf]

/-- The equivalence arrow in (3.2), with the two supplied operators.
No nonvanishing of an operator coefficient is required. -/
theorem eq32_iff (κ : ℂ) {v : ℂ} {f : ℂ → ℂ} (hv : v ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f v⁻¹) :
    original (q κ) f v⁻¹ = 0 ↔ original (p κ) (gauge κ f) v = 0 := by
  rw [← operator_zero_iff _ _ hv hf, operator_eq κ (inv_ne_zero (Complex.slitPlane_ne_zero hv)) hf]

end Cue.Gauge
