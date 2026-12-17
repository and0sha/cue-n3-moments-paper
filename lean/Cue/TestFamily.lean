import Cue.Lebesgue

/-!
# Test-function families in the formal transpose

The dependence on the parameter is a finite sum of entire factors
times fixed smooth test functions. No differentiability of distributions
on parameter-dependent tests is required.
-/

noncomputable section
namespace Cue.TestFamily
open Filter Lebesgue
open scoped Topology ContDiff

def Test (l r : ℝ) (φ : ℝ → ℂ) :=
  ContDiff ℝ ∞ φ ∧ φ =ᶠ[𝓝 l] 0 ∧ φ =ᶠ[𝓝 r] 0

inductive Family (l r : ℝ) : (ℂ → ℝ → ℂ) → Prop
  | term {a : ℂ → ℂ} {φ : ℝ → ℂ} (ha : Differentiable ℂ a) (hf : Test l r φ) :
      Family l r (fun z t => a z * φ t)
  | add {F G} (hF : Family l r F) (hG : Family l r G) :
      Family l r (fun z t => F z t + G z t)

variable {l r : ℝ} {φ : ℝ → ℂ} {F : ℂ → ℝ → ℂ}

theorem Family.test (h : Family l r F) (k : ℂ) : Test l r (F k) := by
  induction h with
  | @term a φ _ hφ =>
    exact ⟨contDiff_const.mul hφ.1, WeakParts.vanish_product hφ.2.1 _,
      WeakParts.vanish_product hφ.2.2 _⟩
  | @add F G _ _ hF hG =>
    exact ⟨hF.1.add hG.1, by simpa using hF.2.1.add hG.2.1,
      by simpa using hF.2.2.add hG.2.2⟩

theorem Test.timesX (h : Test l r φ) : Test l r (fun x : ℝ => (x : ℂ) * φ x) :=
  ⟨Complex.ofRealCLM.contDiff.mul h.1, WeakParts.vanish_product h.2.1 _,
    WeakParts.vanish_product h.2.2 _⟩

theorem Family.timesX (h : Family l r F) :
    Family l r (fun k x => (x : ℂ) * F k x) := by
  induction h with
  | @term a φ ha hφ =>
    convert Family.term ha hφ.timesX using 1
    funext k x
    ring
  | add _ _ hF hG =>
    simp only [mul_add]
    exact hF.add hG

theorem Family.times (h : Family l r F) {b : ℂ → ℂ} (hb : Differentiable ℂ b) :
    Family l r (fun k x => b k * F k x) := by
  induction h with
  | @term a φ ha hφ =>
    convert Family.term (hb.mul ha) hφ using 1
    funext k x
    simp only [Pi.mul_apply, mul_assoc]
  | add _ _ hF hG =>
    simp only [mul_add]
    exact hF.add hG

theorem Family.d (h : Family l r F) :
    Family l r (fun k => deriv (F k)) := by
  induction h with
  | @term a φ ha hφ =>
    have hd : Test l r (deriv φ) := ⟨(contDiff_infty_iff_deriv.mp hφ.1).2,
      WeakParts.vanish_deriv hφ.2.1, WeakParts.vanish_deriv hφ.2.2⟩
    convert Family.term ha hd using 1
    funext k x
    exact deriv_const_mul _ ((contDiff_infty_iff_deriv.mp hφ.1).1 x)
  | @add F G hF hG iF iG =>
    convert iF.add iG using 1
    funext k x
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hF.test k).1).1 x)
      ((contDiff_infty_iff_deriv.mp (hG.test k).1).1 x)

theorem Family.iter (h : Family l r F) (n : ℕ) :
    Family l r (fun k => transposeStep^[n] (F k)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.timesX.d

/-- Polynomial coefficients act on interval tests by finite entire families. -/
theorem coefficient_test (h : Test l r φ) (q : Ring6) :
    Family l r (fun k x => Period.atPoint (Gauge.coordinates k x) q * φ x) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact Family.term (differentiable_const _) h
  | add q v hq hv =>
    simp only [map_add, add_mul]
    exact hq.add hv
  | mul_X q m hq =>
    have hx (k : ℂ) (x : ℝ) : Period.atPoint (Gauge.coordinates k x) (MvPolynomial.X m) =
        Gauge.coordinates k x m := MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, hx]
    by_cases hm : m = 5
    · subst m
      convert hq.timesX using 1
      funext k x
      rw [show Gauge.coordinates k x 5 = x by simp [Gauge.coordinates]]
      ring
    · let b := fun k : ℂ => if m = 4 then k else 0
      have hb : Differentiable ℂ b := by
        by_cases hm4 : m = 4
        · simp only [b, if_pos hm4]; exact differentiable_id
        · simp only [b, if_neg hm4]; exact differentiable_const _
      convert hq.times hb using 1
      funext k x
      rw [show Gauge.coordinates k x m = b k from Function.update_of_ne hm _ _]
      ring

theorem Family.zero (l r : ℝ) : Family l r (fun _ _ => 0) := by
  have hz : Test l r (fun _ => 0) := ⟨contDiff_const, EventuallyEq.rfl, EventuallyEq.rfl⟩
  simpa only [mul_zero] using Family.term (differentiable_const (𝕜 := ℂ) (E := ℂ) (1 : ℂ)) hz

theorem Family.sum (s : Finset ℕ) {G : ℕ → ℂ → ℝ → ℂ} (h : ∀ j, Family l r (G j)) :
    Family l r (fun k x => ∑ j ∈ s, G j k x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Family.zero l r
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem transpose_family (h : Test l r φ) :
    Family l r (fun z => Lebesgue.transpose z φ) := by
  refine Family.sum (Finset.range 7) (G := fun j k x =>
    (-1 : ℂ)^j * (transposeStep^[j] (fun y : ℝ => Gauge.q k j y * φ y)) x) ?_
  intro j
  exact ((coefficient_test h Input.Q[j]!.denote).iter j).times (differentiable_const _)

end Cue.TestFamily
