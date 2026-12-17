import Cue.CompleteAbsolute

/-! # Absolute integrability of the shifted exterior numerator

On b < Re k < c the bound b < -9/2 supplies an integrable comparison
function, even if the Mellin integral at a leading root is divergent.
Any shift depth n > 4(c-b) then works at all three roots. -/
noncomputable section
namespace Cue.ExteriorStrip
open MeasureTheory Filter Set EdgeFactors EdgeResidue EdgeRec EdgeMellin
open ResiduePhysical WeylCutoff Cone PrincipalFinal
open scoped Topology

def strip (b c : ℝ) := {z : ℂ | b < z.re} ∩ {z : ℂ | z.re < c}

def lower (k : ℂ) := min (-5) (k.re-1)
def upper (k : ℂ) := max 0 (k.re+1)
def bound (k : ℂ) := 4*(upper k - lower k)

theorem contains (k : ℂ) : lower k < -9/2 ∧ 0 ≤ upper k ∧ k ∈ strip (lower k) (upper k) :=
  ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),le_max_left _ _,
   lt_of_le_of_lt (min_le_right (-5) _) (sub_one_lt k.re),
   lt_of_lt_of_le (lt_add_one k.re) (le_max_right 0 _)⟩

theorem connected (b c : ℝ) : IsPreconnected (strip b c) :=
  ((convex_halfSpace_gt Complex.reLm.isLinear b).inter
    (convex_halfSpace_lt Complex.reLm.isLinear c)).isPreconnected

variable {b c : ℝ} {k w : ℂ} {n : ℕ}

theorem room (hc : 0 ≤ c) (hk : k ∈ strip b c) (hn : 4*(c-b) < n) (f : Face) :
    -(4*b+9) < (root f k).re+n := by
  have hu : k.re < c := hk.2
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith

theorem num_k (hb : b < -9/2) (hc : 0 ≤ c) (hk : k ∈ strip b c)
    {V : ℂ → ℂ} (hv : Differentiable ℂ V) (hz : -(4*b+9) < (V k).re+n) :
    AnalyticAt ℂ (fun z => numerator false n z (V z)) k := by
  have h := hv.sub_const 1
  refine (FirstJoint.weighted (k := k) hb hc differentiable_id (h.add_const ((n+1:ℕ):ℂ))
    (EdgeParams.shifted false h (n+1)).1 hk.1 hk.2 ?_).1
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  push_cast
  linarith

theorem original_k (hb : b < -9/2) (hc : 0 ≤ c) (hk : k ∈ strip b c)
    (hw : -(4*b+9)+1 < w.re) :
    AnalyticAt ℂ (fun z => mellin (physical false χ z) w) k := by
  simp_rw [← initial_eq]
  refine (FirstJoint.weighted (k := k) (V := fun _ => w-1)
    (H := fun _ => (profile false).val (w-1))
    hb hc differentiable_id (differentiable_const _) (profile false).property.1
    hk.1 hk.2 ?_).1
  rw [Complex.sub_re,Complex.one_re]
  linarith

theorem shifted (hb : b < -9/2) (hc : 0 ≤ c) (hk : k ∈ strip b c)
    (hz : -(4*b+9) < w.re+n) :
    AnalyticAt ℂ (numerator false n k) w ∧
    IntegrableOn (fun s => Physical.original k s *
      (EdgeTranspose.weight (sign false) (w-1+((n+1:ℕ):ℂ)) s *
        ((EdgeRec.next k)^[n+1] (profile false)).val (w-1+((n+1:ℕ):ℂ)) s)) (EdgeWeak.I false) := by
  let F := (EdgeRec.next k)^[n+1] (profile false)
  have hz' : -(4*b+9) < (w-1+((n+1:ℕ):ℂ)).re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    push_cast
    linarith
  obtain ⟨ha,hi⟩ := FirstJoint.weighted (P := fun _ => k) hb hc
    (differentiable_const _) differentiable_id F.property.1 hk.1 hk.2 hz'
  exact ⟨ha.comp (f := fun z => z-1+((n+1:ℕ):ℂ))
    ((analyticAt_id.sub analyticAt_const).add analyticAt_const),hi⟩

end Cue.ExteriorStrip
