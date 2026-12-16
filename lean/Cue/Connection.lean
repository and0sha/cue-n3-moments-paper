import Cue.Frobenius
import Cue.Transverse
import Cue.Faces
import Cue.Laurent

/-!
From the common endpoint profiles to (4.5). The data here are
functions, not the values of their residues. The comparison starts
on an open subset of the initial Mellin half-plane. The singular
coefficients and their normalization follow by analytic continuation.
-/

noncomputable section
namespace Cue.Connection
open Cue.Endpoint Cue.Frobenius Cue.Mellin Cue.Cone Complex Filter
open scoped Topology ContDiff Real

variable {a b k : ℂ} {f : ℝ → ℂ} {F G : ℂ → ℂ}

/-- The identity theorem in the form needed for the Mellin comparison. -/
theorem continue_eq (hF : Meromorphic F) (hG : Meromorphic G)
    (he : F =ᶠ[𝓝 a] G) (p : ℂ) : F =ᶠ[𝓝[≠] p] G := by
  let H := fun z => F z - G z
  have hm : Meromorphic H := fun z => (hF z).sub (hG z)
  let S := {z : ℂ | ∀ᶠ w in 𝓝[≠] z, H w = 0}
  have hc : Sᶜ = {z | ∀ᶠ w in 𝓝[≠] z, H w ≠ 0} := by
    ext z
    change (¬ ∀ᶠ w in 𝓝[≠] z, H w = 0) ↔ ∀ᶠ w in 𝓝[≠] z, H w ≠ 0
    constructor
    · exact (hm z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    · intro hn hz
      obtain ⟨w, h₁, h₂⟩ := (hn.and hz).exists
      exact h₁ h₂
  have hs : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, hc]
      exact isOpen_setOf_eventually_nhdsWithin
    · exact isOpen_setOf_eventually_nhdsWithin
  have ha : a ∈ S := (he.mono (fun z hz => sub_eq_zero.mpr hz)).filter_mono nhdsWithin_le_nhds
  have hp : p ∈ S := by rw [hs.eq_univ ⟨a,ha⟩]; exact Set.mem_univ p
  exact Filter.Eventually.mono hp (fun _ h => sub_eq_zero.mp h)

theorem congr_residue (h : HasResidue F a b) (he : F =ᶠ[𝓝[≠] a] G) :
    HasResidue G a b := by
  obtain ⟨g,hg,hb,h⟩ := h
  refine ⟨g,hg,hb,?_⟩
  filter_upwards [h, he] with z hz h'
  rw [← h', hz]

theorem mul_residue (h : HasResidue F a b) (hg : AnalyticAt ℂ G a) :
    HasResidue (fun w => G w * F w) a (G a * b) := by
  obtain ⟨g,ha,hb,he⟩ := h
  refine ⟨_,hg.mul ha,by simp [hb],?_⟩
  filter_upwards [he] with z hz
  simp only [Pi.mul_apply, hz]
  ring

/-- The factor of two in the radial exponent halves the residue. -/
theorem radial (hf : ContDiff ℝ ∞ f) (a : ℂ) :
    HasResidue (fun w => ac f (2*(w-a))) a (f 0 / 2) := by
  obtain ⟨g,hg,hb,he⟩ := residue_zero hf
  have h : AnalyticAt ℂ (fun z => 2*(z-a)) a :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hg' : AnalyticAt ℂ g (2*(a-a)) := by simpa
  have ht : Tendsto (fun z => 2*(z-a)) (𝓝[≠] a) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (h.continuousAt.continuousWithinAt (s := {a}ᶜ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (show z ≠ a from hz))
  refine ⟨fun z => g (2*(z-a)) / 2,
    (hg'.comp (f := fun z => 2*(z-a)) h).div analyticAt_const (by norm_num), by simp [hb], ?_⟩
  filter_upwards [ht.eventually he] with w hw
  simp only [sub_zero] at hw
  simp only [hw]
  ring

/-- The three shared profiles can include arbitrary smooth cutoffs.
Only the indicated endpoint values matter in the final ratios. -/
structure Profiles where
  unscaled : ℝ → ℂ
  radial : ℝ → ℂ
  pair : ℝ → ℂ
  h₄ : ContDiff ℝ ∞ unscaled
  h₃ : ContDiff ℝ ∞ radial
  h₂ : ContDiff ℝ ∞ pair

namespace Profiles

variable (s : Profiles)

def scaled (k w : ℂ) :=
  ac s.radial (2*(w-w₃ k)) + ac s.pair (w-w₂ k)

def model (k : ℂ) (J : ℂ → ℂ) (w : ℂ) :=
  ac s.unscaled (w-w₄ k) + J w * s.scaled k w

theorem model_meromorphic (k : ℂ) (hJ : Meromorphic F) : Meromorphic (s.model k F) := by
  intro w
  refine (mode_meromorphic (w₄ k) s.h₄ w).add ((hJ w).mul
    (MeromorphicAt.add ?_ (mode_meromorphic (w₂ k) s.h₂ w)))
  exact (ac_meromorphic s.h₃ (2*(w-w₃ k))).comp_analyticAt
    (g := fun t => 2*(t-w₃ k)) (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

/-- Before continuation, the three endpoints are ordinary integrals. -/
theorem actual_endpoints (hk : -1 < k.re) {w : ℂ} (hw : 0 < w.re) (J : ℂ → ℂ) :
    s.model k J w =
      raw s.unscaled (w-w₄ k) +
        J w * (raw s.radial (2*(w-w₃ k)) + raw s.pair (w-w₂ k)) := by
  unfold model scaled
  rw [ac_eq_raw s.h₄, ac_eq_raw s.h₃, ac_eq_raw s.h₂]
  all_goals norm_num [w₄,w₃,w₂]; linarith

private theorem avoid (hk : Nonresonant k) (n : ℕ) :
    w₃ k - w₄ k + n ≠ 0 ∧ w₂ k - w₄ k + n ≠ 0 ∧
    2*(w₄ k - w₃ k) + n ≠ 0 ∧ 2*(w₂ k - w₃ k) + n ≠ 0 ∧
    w₄ k - w₂ k + n ≠ 0 ∧ w₃ k - w₂ k + n ≠ 0 := by
  have a₁ := (avoid_translates hk (2*(n:ℤ))).1
  have a₂ := (avoid_translates hk n).2.2
  have a₃ := (avoid_translates hk (-(n:ℤ))).1
  have a₄ := (avoid_translates hk (-(n:ℤ))).2.1
  have a₅ := (avoid_translates hk (-(n:ℤ))).2.2
  have a₆ := (avoid_translates hk (2*(n:ℤ))).2.1
  push_cast at *
  refine ⟨fun h => a₁ ?_, fun h => a₂ ?_, fun h => a₃ ?_, fun h => a₄ ?_,
      fun h => a₅ ?_, fun h => a₆ ?_⟩
  all_goals first | linear_combination h | linear_combination -h | linear_combination h/2

private theorem radial_off (w : ℂ) (h : ∀ n : ℕ, 2*(w-w₃ k) + n ≠ 0) :
    HasResidue (fun t => ac s.radial (2*(t-w₃ k))) w 0 :=
  zero_residue ((ac_regular s.h₃ h).comp (f := fun t => 2*(t-w₃ k))
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))

def Claims (k : ℂ) (J F : ℂ → ℂ) :=
  HasResidue F (w₄ k) (s.unscaled 0) ∧
  HasResidue F (w₃ k) (J (w₃ k) * (s.radial 0 / 2)) ∧
  HasResidue F (w₂ k) (J (w₂ k) * s.pair 0)

def Regular (k : ℂ) (J : ℂ → ℂ) :=
  AnalyticAt ℂ J (w₄ k) ∧ AnalyticAt ℂ J (w₃ k) ∧ AnalyticAt ℂ J (w₂ k)

theorem model_residues (hk : Nonresonant k) (h : Regular k F) :
    s.Claims k F (s.model k F) := by
  have hx := avoid hk
  refine ⟨?_, ?_, ?_⟩
  · have h₃ := s.radial_off (k := k) (w₄ k) (fun n => (hx n).2.2.1)
    have h₂ := mode_off s.h₂ (fun n => (hx n).2.2.2.2.1)
    simpa only [add_zero,mul_zero] using
      (mode_residue (w₄ k) s.h₄).add (mul_residue (h₃.add h₂) h.1)
  · have h₄ := mode_off s.h₄ (fun n => (hx n).1)
    have h₂ := mode_off s.h₂ (fun n => (hx n).2.2.2.2.2)
    simpa only [add_zero,zero_add] using
      h₄.add (mul_residue ((Connection.radial s.h₃ (w₃ k)).add h₂) h.2.1)
  · have h₄ := mode_off s.h₄ (fun n => (hx n).2.1)
    have h₃ := s.radial_off (k := k) (w₂ k) (fun n => (hx n).2.2.2.1)
    simpa only [zero_add] using
      h₄.add (mul_residue (h₃.add (mode_residue (w₂ k) s.h₂)) h.2.2)
end Profiles

namespace Profiles

variable (s : Profiles) (e : Expansion)

/-- A representation on an open patch of the original half-plane.
The remainder can have other poles, but must be regular at the three
specific faces. No leading coefficients are given in this predicate. -/
def Represents (k : ℂ) (J : ℂ → ℂ) : Prop :=
  ∃ (R : ℂ → ℂ) (z : ℂ), Meromorphic R ∧ Regular k R ∧ 0 < z.re ∧
    ∀ᶠ w in 𝓝 z, mellin (e.physical k) w =
      raw s.unscaled (w-w₄ k) +
        J w * (raw s.radial (2*(w-w₃ k)) + raw s.pair (w-w₂ k)) + R w

theorem extract (hk : Nonresonant k) (hk' : -1 < k.re)
    (hm : Meromorphic F) (h : Regular k F) (hrep : s.Represents e k F) :
    e.F₄ 0 = s.unscaled 0 ∧
    e.F₃ 0 = F (w₃ k) * (s.radial 0 / 2) ∧
    e.F₂ 0 = F (w₂ k) * s.pair 0 := by
  obtain ⟨R,z,hr,hr',hz,he⟩ := hrep
  have hg : (fun w => s.model k F w + R w) =ᶠ[𝓝 z] e.transform k := by
    filter_upwards [he, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz]
      with w hw hw'
    rw [actual_endpoints s hk' hw', ← hw, (e.original hk' hw').2]
  have heq := continue_eq (F := fun w => s.model k F w + R w)
    (fun w => (s.model_meromorphic k hm w).add (hr w)) (e.meromorphic k) hg
  obtain ⟨h₄,h₃,h₂⟩ := s.model_residues hk h
  obtain ⟨p₄,p₃,p₂⟩ := e.residues hk
  refine ⟨?_,?_,?_⟩
  · simpa only [add_zero] using p₄.unique
      (congr_residue (h₄.add (zero_residue hr'.1)) (heq _))
  · simpa only [add_zero] using p₃.unique
      (congr_residue (h₃.add (zero_residue hr'.2.1)) (heq _))
  · simpa only [add_zero] using p₂.unique
      (congr_residue (h₂.add (zero_residue hr'.2.2)) (heq _))

/-- Equation (4.5) for any two smooth Frobenius expansions admitting
the common endpoint decomposition. The endpoint functions can differ
from constants throughout the interval. -/
theorem ratios (hk : Nonresonant k) (hk' : -1 < k.re)
    (h₄ : s.unscaled 0 ≠ 0) (h₃ : s.radial 0 ≠ 0) (h₂ : s.pair 0 ≠ 0)
    (left right : Expansion)
    (hl : s.Represents left k (fun w => Jminus Gamma w (p k)))
    (hr : s.Represents right k (fun w => Jplus Gamma w (p k))) :
    left.F₄ 0 / right.F₄ 0 = 1 ∧
    left.F₃ 0 / right.F₃ 0 = 2 * cos (π * k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π * k) := by
  have a := Faces.regular hk (w₄ k) (.inr (.inr rfl))
  have b := Faces.regular hk (w₃ k) (.inr (.inl rfl))
  have c := Faces.regular hk (w₂ k) (.inl rfl)
  obtain ⟨l₄,l₃,l₂⟩ := s.extract left hk hk' (split_meromorphic k).2 ⟨a.2,b.2,c.2⟩ hl
  obtain ⟨r₄,r₃,r₂⟩ := s.extract right hk hk' (split_meromorphic k).1 ⟨a.1,b.1,c.1⟩ hr
  rw [l₄,r₄,l₃,r₃,l₂,r₂,div_self h₄]
  have hx := scaledRatios (G := Gamma) Gamma_mul_Gamma_one_sub hk
    (div_ne_zero h₃ (by norm_num : (2:ℂ) ≠ 0)) h₂
  simpa only [true_and, mul_comm (s.radial 0 / 2), mul_comm (s.pair 0)] using hx.2.2

/-- Only values at zero are fixed by the normalization. Derivatives
of the profiles and residues at all other poles remain unrestricted. -/
theorem normalized (hk : Nonresonant k) (hk' : -1 < k.re)
    (h₄ : s.unscaled 0 = firstExterior k)
    (h₃ : s.radial 0 = 2 * radialFactor k)
    (h₂ : s.pair 0 = pairFactor k)
    (left right : Expansion)
    (hl : s.Represents left k (fun w => Jminus Gamma w (p k)))
    (hr : s.Represents right k (fun w => Jplus Gamma w (p k))) :
    left.F₄ 0 / right.F₄ 0 = 1 ∧
    left.F₃ 0 / right.F₃ 0 = 2 * cos (π * k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π * k) :=
  s.ratios hk hk' (h₄.symm ▸ firstExterior_ne hk)
    (by rw [h₃]; exact mul_ne_zero (by norm_num) (radialFactor_ne hk))
    (by rw [h₂]; exact pairFactor_ne hk) left right hl hr

end Profiles

end Cue.Connection
