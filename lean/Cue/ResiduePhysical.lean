import Cue.ResidueTerms

/-!
# Physical Mellin residues after finite subtraction

The chart identity uses the unevaluated half-plane integrals. A chart
expansion of the Mellin integral is still required. In contrast, the
passage to residues uses neither a global meromorphic remainder nor an
exact identity with a full Frobenius series. An error of order eight
in the original variable suffices throughout the common k-strip.
-/
noncomputable section
namespace Cue.ResiduePhysical

open MeasureTheory Complex Filter Cone Frobenius Endpoint Connection Mellin
open ResidueWindow ResidueTerms
open scoped Topology Real

def sign (i : Bool) : ℝ := if i then -1 else 1

def physical (i : Bool) (χ : ℝ → ℂ) (k : ℂ) := Strip.physical (sign i) χ k

/-- The finite chart identity is needed on a nonempty open patch only.
An ordinary Mellin convergence proof is supplied separately below. -/
structure Charts (s : Profiles) (k : ℂ) (i : Bool) (χ : ℝ → ℂ) (b : ℝ) where
  cutoff : χ =ᶠ[𝓝 0] (fun _ => 1)
  R : ℂ → ℂ
  terms : Subtractions k b R
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2*k.re - 1
  charts : ∀ᶠ w in 𝓝 z, mellin (physical i χ k) w =
    raw s.unscaled (w - w₄ k) +
      Strip.H (Models.side i) 6 k w * raw s.radial (2*(w-w₃ k)) +
      Strip.H (Models.side i) 1 k w * raw s.pair (w-w₂ k) + R w

variable {s : Profiles} {k : ℂ} {i : Bool} {χ : ℝ → ℂ} {b : ℝ}
  {e : Expansion} {F : ℂ → ℂ}

def model (s : Profiles) (k : ℂ) (i : Bool) :=
  (Strip.scaled k s).model k (fun w => Models.J i w k)

def continuation (h : Charts s k i χ b) (w : ℂ) := model s k i w + h.R w

private theorem raw_scale (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    raw (fun t => c * f t) z = c * raw f z := by
  unfold raw
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem agreement (h : Charts s k i χ b) (hk : -1 < k.re) :
    mellin (physical i χ k) =ᶠ[𝓝 h.z] continuation h := by
  filter_upwards [h.charts,(isOpen_lt continuous_const continuous_re).mem_nhds h.lower,
    (isOpen_lt continuous_re continuous_const).mem_nhds h.upper] with w he hw ht
  rw [he,(Models.original i (show (0:ℝ)<6 by norm_num) hk hw ht).2,
    (Models.original i zero_lt_one hk hw ht).2, continuation,model,
    Profiles.actual_endpoints _ hk hw]
  simp only [Strip.scaled, raw_scale, Models.continued]
  ring

theorem meromorphic (h : Charts s k i χ b) :
    MeromorphicOn (continuation h) (ResidueAvoid.window k b) := by
  have hj : Meromorphic (fun w => Models.J i w k) := by
    cases i
    · exact (split_meromorphic k).1
    · exact (split_meromorphic k).2
  exact fun w hw => ((Strip.scaled k s).model_meromorphic k hj w).add
    (h.terms.meromorphic w hw)

theorem chart_residues (h : Charts s k i χ b) (hk : -1 < k.re)
    (hb : b < (w₄ k).re) (hn : Nonresonant k) :
    (Strip.scaled k s).Claims k (fun w => Models.J i w k) (continuation h) := by
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk hb hn
  have hj (p : ℂ) (hp : Face k p) : AnalyticAt ℂ (fun w => Models.J i w k) p := by
    cases i
    · exact (Faces.regular hn p hp).1
    · exact (Faces.regular hn p hp).2
  obtain ⟨h₄,h₃,h₂⟩ := (Strip.scaled k s).model_residues hn
    (show Profiles.Regular k (fun w => Models.J i w k) from
      ⟨hj _ (.inr (.inr rfl)),hj _ (.inr (.inl rfl)),hj _ (.inl rfl)⟩)
  refine ⟨?_,?_,?_⟩
  · simpa only [add_zero] using h₄.add (h.terms.residue hn (.inr (.inr rfl)) p₄)
  · simpa only [add_zero] using h₃.add (h.terms.residue hn (.inr (.inl rfl)) p₃)
  · simpa only [add_zero] using h₂.add (h.terms.residue hn (.inl rfl) p₂)

/-- Compute the physical residues directly, without a Frobenius input,
if ordinary convergence on the initial patch has already been proved. -/
theorem physical_residues (h : Charts s k i χ b) (hk : -1 < k.re)
    (hb : b < (w₄ k).re) (hn : Nonresonant k)
    (hc : ∀ᶠ w in 𝓝 h.z, MellinConvergent (physical i χ k) w) :
    ∃ G : ℂ → ℂ, MeromorphicOn G (ResidueAvoid.window k b) ∧
      (∀ᶠ w in 𝓝 h.z, HasMellin (physical i χ k) w (G w)) ∧
      (Strip.scaled k s).Claims k (fun w => Models.J i w k) G ∧
      ∀ F : ℂ → ℂ, MeromorphicOn F (ResidueAvoid.window k b) →
        mellin (physical i χ k) =ᶠ[𝓝 h.z] F →
        ∀ p ∈ ResidueAvoid.window k b, G =ᶠ[𝓝[≠] p] F := by
  refine ⟨continuation h, meromorphic h, ?_, chart_residues h hk hb hn, ?_⟩
  · filter_upwards [hc,agreement h hk] with w hw he
    exact ⟨hw,he⟩
  · intro F hf he p hp
    exact continue_on (ResidueAvoid.connected hk (faces_mem hk hb).1 h.lower h.upper) (meromorphic h) hf
      (ResidueAvoid.strip hk (faces_mem hk hb).1 h.lower h.upper)
      ((agreement h hk).symm.trans he) hp

theorem extract (h : Charts s k i χ b) (hk : -1 < k.re)
    (hb : b < (w₄ k).re) (hn : Nonresonant k)
    (he : finite b (physical i χ k) k e) :
    e.F₄ 0 = s.unscaled 0 ∧
    e.F₃ 0 = Models.J i (w₃ k) k * (transverseScale k 6 * s.radial 0 / 2) ∧
    e.F₂ 0 = Models.J i (w₂ k) k * (transverseScale k 1 * s.pair 0) := by
  obtain ⟨p₄,p₃,p₂⟩ := ResidueAvoid.faces hk hb hn
  have ho : ∀ᶠ w in 𝓝 h.z, HasMellin (physical i χ k) w
      (transform e (physical i χ k) k w) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h.lower] with w hw
    exact original he hk hb hw
  obtain ⟨G,_,_,⟨h₄,h₃,h₂⟩,hu⟩ :=
    physical_residues h hk hb hn (ho.mono fun _ hx => hx.1)
  have hg := hu (transform e (physical i χ k) k) (fun _ hw => ResidueWindow.meromorphic he _ hw.1) (ho.mono fun _ hx => hx.2)
  obtain ⟨a₄,a₃,a₂⟩ := residues he hk hb hn
  exact ⟨a₄.unique (congr_residue h₄ (hg _ p₄)),a₃.unique (congr_residue h₃ (hg _ p₃)),
    a₂.unique (congr_residue h₂ (hg _ p₂))⟩

private theorem scale_ne (hn : Nonresonant k) {c : ℝ} (hc : 0 < c) :
    transverseScale k c ≠ 0 := by
  have h := radialFactor_ne hn
  unfold radialFactor at h
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hc.ne')))
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2

/-- Finite order at the physical wall suffices for the ratios.
The bound k.re < -1/2 follows from the nonempty initial patch. -/
theorem ratios (hk : -1 < k.re) (hn : Nonresonant k)
    (h₄ : s.unscaled 0 ≠ 0) (h₃ : s.radial 0 ≠ 0) (h₂ : s.pair 0 ≠ 0)
    {left right : Expansion}
    (hl : Charts s k true χ (-8)) (hr : Charts s k false χ (-8))
    (hl' : finite (-8) (physical true χ k) k left)
    (hr' : finite (-8) (physical false χ k) k right) :
    left.F₄ 0 / right.F₄ 0 = 1 ∧
    left.F₃ 0 / right.F₃ 0 = 2 * cos (π * k) ∧
    left.F₂ 0 / right.F₂ 0 = -cot (π * k) := by
  have hb := eight (show k.re < -1/2 by linarith [hl.lower,hl.upper])
  obtain ⟨l₄,l₃,l₂⟩ := extract hl hk hb hn hl'
  obtain ⟨r₄,r₃,r₂⟩ := extract hr hk hb hn hr'
  rw [l₄,r₄,l₃,r₃,l₂,r₂,div_self h₄]
  have hx := scaledRatios (G := Gamma) Gamma_mul_Gamma_one_sub hn
    (div_ne_zero (mul_ne_zero (scale_ne hn (show (0:ℝ) < 6 by norm_num)) h₃)
      (show (2:ℂ) ≠ 0 by norm_num))
    (mul_ne_zero (scale_ne hn zero_lt_one) h₂)
  simpa only [true_and, Models.J, if_true, Bool.false_eq_true, if_false,
    mul_comm (transverseScale k 6 * s.radial 0 / 2),mul_comm (transverseScale k 1 * s.pair 0)] using hx.2.2

end Cue.ResiduePhysical
