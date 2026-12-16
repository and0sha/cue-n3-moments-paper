import Cue.WallPairLine
import Cue.PairWeight

/-! # Combining both signs in the substitution Q = 3 t² / 2.
The Jacobian is handled on the open half-line, away from the fold. -/
noncomputable section
namespace Cue.WallPairFold
open MeasureTheory Set Filter PairChart PairWeight WallPairLine

def gap (Q : ℝ) := Real.sqrt (2*Q/3)

theorem gap_q {t : ℝ} (ht : 0 ≤ t) : gap (q t) = t := by
  rw [gap,show 2*q t/3 = t^2 by unfold q;ring, Real.sqrt_sq ht]

theorem image : q '' Ioi 0 = Ioi 0 := by
  ext Q
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 0 < t at ht
    unfold q
    exact (show 0 < 3*t^2/2 by positivity)
  · intro hQ
    change 0 < Q at hQ
    refine ⟨gap Q,show 0 < gap Q by unfold gap;positivity,?_⟩
    rw [q,gap,Real.sq_sqrt (by positivity)]
    ring

def folded (f : ℝ × ℝ → ℂ) (γ Q z : ℝ) :=
  (branch f γ (gap Q) z + branch f γ (-gap Q) z) / ((deriv q (gap Q) : ℝ) : ℂ)

theorem fold (γ : ℝ) {f : ℝ × ℝ → ℂ} (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun Q => ∫ z, folded f γ Q z) (Ioi 0) ∧
    (∫ p, f p) = ∫ Q in Ioi 0, ∫ z, folded f γ Q z := by
  obtain ⟨hg,hb,he⟩ := line γ hm hi
  let g := fun t => ∫ z, branch f γ t z
  have h1 : IntegrableOn g (Ioi 0) := hg.integrableOn
  have h2 : IntegrableOn (fun t => g (-t)) (Ioi 0) := hg.comp_neg.integrableOn
  have hs : (∫ t, g t) = ∫ t in Ioi 0, g t + g (-t) := by
    rw [integral_add h1 h2, integral_comp_neg_Ioi, neg_zero,
      ← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hg, compl_Ioi]
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivWithinAt q (3*x) (Ioi 0) x :=
    (q_deriv _).hasDerivWithinAt
  have hin : InjOn q (Ioi 0) := fun x hx y hy heq => by
    rw [← gap_q (show 0 ≤ x from le_of_lt hx),heq,gap_q (show 0 ≤ y from le_of_lt hy)]
  have hneg : ∀ᵐ t, Integrable (branch f γ (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hb
  have hrad : (fun t => |3*t| • ∫ z, folded f γ (q t) z) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => g t + g (-t)) := by
    filter_upwards [ae_restrict_of_ae hb,ae_restrict_of_ae hneg,
      ae_restrict_mem measurableSet_Ioi] with t ht hn hp
    change 0 < t at hp
    simp only [folded,gap_q hp.le,integral_div,(q_deriv t).deriv,integral_add ht hn,
      abs_of_pos (show 0 < 3*t by positivity),Complex.real_smul]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  let F := fun Q => ∫ z, folded f γ Q z
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f' := fun t => 3*t) hd hin F
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun t => 3*t) hd hin F
  rw [image] at hint heq
  exact ⟨hint.mpr ((h1.add h2).congr hrad.symm), he.trans (hs.trans
    ((integral_congr_ae hrad.symm).trans heq.symm))⟩

end Cue.WallPairFold
