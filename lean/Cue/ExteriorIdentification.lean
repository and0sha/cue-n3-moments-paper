import Cue.ExteriorMellin

/-! # Identification of the actual exterior residues on the entire nonresonant set -/
noncomputable section
namespace Cue.ExteriorIdentification
open Filter Set Cone ExteriorGerm ExteriorStrip ExteriorMellin
open ResidueWindow Endpoint EdgeFactors EdgeResidue EdgeData
open scoped Topology

variable {k : ℂ} {e : Frobenius.Expansion} {n : ℕ}

/-- The recurrence at large Re w determines the cleared germ at the pole. -/
theorem comparison (h : Matches k e) (hn : bound k < n) (f : Face) :
    ∀ᶠ w in 𝓝[≠] (root f k),
      (w-root f k)*tailProd f n k w * continued k e w = numerator false n k w := by
  obtain ⟨hb,hc,hk⟩ := contains k
  let a := -(4*lower k+9)
  let z : ℂ := ↑(a+2)
  let U := region (a-n)
  have hz : z ∈ U := by
    change a-n < (↑(a+2:ℝ):ℂ).re
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : root f k ∈ U := by
    change -(4*lower k+9)-n < (root f k).re
    linarith [room hc hk hn f]
  have hl : MeromorphicOn
      (fun w => (w-root f k)*tailProd f n k w * continued k e w) U := by
    intro w _
    exact (((analyticAt_id.sub analyticAt_const).mul
      ((diff_w f n k).analyticAt w)).meromorphicAt).mul (ExteriorMellin.meromorphic h w)
  have hr : MeromorphicOn (numerator false n k) U := by
    intro w hw
    change a-n < w.re at hw
    exact (shifted hb hc hk (show -(4*lower k+9) < w.re+n from sub_lt_iff_lt_add.mp hw)).1.meromorphicAt
  refine continue_on (connected_region _) hl hr hz ?_ hp
  have hz' : a+1 < z.re := by simp only [z,Complex.ofReal_re];linarith
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz'] with w hw
  rw [← product,← (ExteriorMellin.right h (lt_trans (high k) hw)).2]
  exact ExteriorTransfer.finite hb hc hk hw n

theorem identified (hk : Nonresonant k) (h : Matches k e) (f : Face) :
    HasResidue (continued k e) (root f k) (CompleteAbsolute.exterior f k) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (bound k)
  obtain ⟨hb,hc,hk'⟩ := contains k
  have ht := (diff_w f n k).analyticAt (root f k)
  have hd := nonzero_of_nonresonant f n hk
  have ha := (shifted hb hc hk' (room hc hk' hn f)).1
  refine ⟨fun w => numerator false n k w / tailProd f n k w,ha.div ht hd,
    ExteriorTransfer.answer_eq hk hn f,?_⟩
  filter_upwards [comparison h hn f,mem_nhdsWithin_of_mem_nhds
    (ht.continuousAt.eventually_ne hd)] with w he hw
  rw [div_eq_iff hw,← he]
  ring

theorem coefficient_eq (hk : Nonresonant k) (h : Matches k e) (f : Face) :
    coefficient e f = CompleteAbsolute.exterior f k :=
  (residues hk h f).unique (identified hk h f)

end Cue.ExteriorIdentification
