import Cue.AbsoluteQuarter
import Cue.AbsoluteTelescope

/-! # Three logarithmic transitions, proved for the original integral -/
noncomputable section
namespace Cue.AbsoluteTransitions
open Complex Filter Set EdgeFactors Cone AbsoluteDecay AbsoluteCoalesce AbsoluteTelescope
open scoped Topology

theorem slope₄ (c : ℂ) : HasDerivAt (root .triple) (-4) c := by
  simpa only [root,w₄,mul_one] using
    (((hasDerivAt_id' c).const_mul (-4:ℂ)).sub_const 9)

theorem slope₃ (c : ℂ) : HasDerivAt (root .radial) (-3) c := by
  simpa only [root,w₃,mul_one] using
    (((hasDerivAt_id' c).const_mul (-3:ℂ)).sub_const 5)

theorem slope₂ (c : ℂ) : HasDerivAt (root .pair) (-2) c := by
  simpa only [root,w₂,mul_one] using
    (((hasDerivAt_id' c).const_mul (-2:ℂ)).sub_const (5/2))

theorem around {a b : ℝ} {c : ℂ} (h : a < c.re ∧ c.re < b) :
    ∀ᶠ z in 𝓝[≠] c, Nonresonant z ∧ (a < z.re ∧ z.re < b) := by
  exact (ExteriorContinuation.nearby c).and
    ((continuous_re.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)).filter_mono
      nhdsWithin_le_nhds)

theorem four : ∃ L : ℂ, ∀ᶠ x in atTop,
    ‖W (-7) x * M x (-4) - (AbsoluteValues.b*x + L)‖ ≤ rate x := by
  refine combined (by norm_num) ExteriorCancellation.four.1 ExteriorCancellation.four.2
    (by norm_num [root,w₄]) (by norm_num [root,w₃]) (slope₄ _) (slope₃ _) (by norm_num) ?_
  filter_upwards [around (show -33/8 < (-4:ℂ).re ∧ (-4:ℂ).re < -31/8 by norm_num)]
    with k hk
  exact AbsoluteEdges.four hk.1 hk.2

theorem halves : ∃ L : ℂ, ∀ᶠ x in atTop,
    ‖W (-(5/2)) x * M x (-5/2) - (AbsoluteValues.c*x + L)‖ ≤ rate x := by
  refine combined (by norm_num) ExteriorCancellation.halves.1 ExteriorCancellation.halves.2
    (by norm_num [root,w₃]) (by norm_num [root,w₂]) (slope₃ _) (slope₂ _) (by norm_num) ?_
  filter_upwards [around (show -21/8 < (-5/2:ℂ).re ∧ (-5/2:ℂ).re < -19/8 by norm_num)]
    with k hk
  exact AbsoluteEdges.halves hk.1 hk.2

theorem increments (u : ℝ) :
    ∀ᶠ x in atTop, ‖(M (x+u) (-5/4) - M x (-5/4)) - AbsoluteQuarter.d*u‖ ≤ rate x := by
  have h := difference u (by norm_num) AbsoluteQuarter.residue
    (by norm_num [root,w₂]) (slope₂ _) (by
      filter_upwards [around
        (show -11/8 < (-5/4:ℂ).re ∧ (-5/4:ℂ).re < -9/8 by norm_num)] with k hk
      exact AbsoluteEdges.increment u hk.1 hk.2)
  rw [show (-2:ℂ)*(-AbsoluteQuarter.d/2) = AbsoluteQuarter.d by ring] at h
  exact h

theorem quarter : ∃ L : ℂ, ∀ᶠ x in atTop,
    ‖M x (-5/4) - (AbsoluteQuarter.d*x + L)‖ ≤ rate x / (1 - rate 1) := by
  let F (x : ℝ) := M x (-5/4) - AbsoluteQuarter.d*x
  have h (u : ℝ) : ∀ᶠ x in atTop, ‖F (x+u) - F x‖ ≤ rate x := by
    filter_upwards [increments u] with x hx
    rwa [show F (x+u) - F x = (M (x+u) (-5/4) - M x (-5/4)) - AbsoluteQuarter.d*u by
      unfold F;rw [ofReal_add];ring]
  obtain ⟨L,hL⟩ := finish h
  refine ⟨L,?_⟩
  filter_upwards [hL] with x hx
  rwa [← sub_sub]

end Cue.AbsoluteTransitions
