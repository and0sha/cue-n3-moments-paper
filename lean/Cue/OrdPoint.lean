import Cue.OrdRegular
import Cue.BasisLift

/-! # The original moment satisfies the ordinary equation on both rays

Inside the wall, a common open interval is obtained for any compact
parameter set in the half-plane. No regularity assumption on the
original integral is required. -/
noncomputable section
namespace Cue.OrdPoint
open OrdBase OrdJet OrdLift OrdIdentity OrdRegular ResiduePhysical Set Filter
open scoped Topology ContDiff

variable {b R : ℝ} {k : ℂ}

def region (b R : ℝ) := {z : ℂ | b < z.re} ∩ Metric.ball (0:ℂ) R

theorem opened (b R : ℝ) : IsOpen (region b R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

theorem connected (b R : ℝ) : IsPreconnected (region b R) :=
  ((convex_halfSpace_gt Complex.reLm.isLinear b).inter (convex_ball (0:ℂ) R)).isPreconnected

theorem jets (hb : -1 < b) (hb' : b < 0) (R : ℝ) :
    ∃ l ∈ Ioo (0:ℝ) 1, ∀ n : ℕ, Jet (region b R) l n Physical.original := by
  let K := {z : ℂ | b ≤ z.re} ∩ Metric.closedBall (0:ℂ) R
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_re)
  have hd : region b R ⊆ K :=
    fun z h => ⟨(show b < z.re from h.1).le,Metric.ball_subset_closedBall h.2⟩
  have hu := BasisLead.uniform hc (fun _ h => hb.trans_le h.1)
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hu.and (BasisLift.lift hb hb'))
  obtain ⟨l,hl,h1⟩ := exists_between (max_lt ha (zero_lt_one : (0:ℝ)<1))
  have hp := (max_lt_iff.mp hl).2
  have ht : Ioo l 1 ⊆ Ioo a 1 := Ioo_subset_Ioo ((max_lt_iff.mp hl).1.le) le_rfl
  refine ⟨l,⟨hp,h1⟩,full (opened _ _) (fun _ h => h.1) hb hb' hp ?_ ?_⟩
  · exact fun _ hs => recover (hp.trans hs.1) hs.2 (he (ht hs)).2
  · exact fun z hz _ hs => (he (ht hs)).1 z (hd hz)

theorem inside (hk : -1 < k.re) :
    ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), ContDiffAt ℝ 6 (Physical.original k) s ∧
      (∑ j ∈ Finset.range 7, q k j s * iteratedDeriv j (Physical.original k) s) = 0 := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hk (by norm_num : (-1:ℝ) < 0))
  obtain ⟨hk',hb''⟩ := lt_min_iff.mp hb'
  obtain ⟨l,hl,hj⟩ := jets hb hb'' (‖k‖+5)
  have hu : k ∈ region b (‖k‖+5) :=
    ⟨hk',by simp [Metric.mem_ball]⟩
  have h4 : (4:ℂ) ∈ region b (‖k‖+5) := by
    refine ⟨hb''.trans (by norm_num),?_⟩
    simp only [Metric.mem_ball,dist_zero_right]
    norm_num
    linarith [norm_nonneg k]
  apply mem_nhdsLT_iff_exists_Ioo_subset.mpr
  exact ⟨l,hl.2,fun _ hs => classical (opened _ _) (connected _ _) h4 hl.1 (hj 6) hu hs⟩

theorem physical (i : Bool) (hk : -1 < k.re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ContDiffAt ℝ 6 (fun x => Physical.original k (1+sign i*x)) t ∧
      (∑ j ∈ Finset.range 7, q k j (↑(1+sign i*t)) * (sign i:ℂ)^j *
        iteratedDeriv j (fun x => Physical.original k (1+sign i*x)) t) = 0 := by
  cases i with
  | false => exact OrdFinal.physical (.inr rfl)
  | true =>
    obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inside hk)
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨1-a,sub_pos.mpr (show a < 1 from ha),?_⟩
    intro t ht
    have hs : 1 + sign true * t ∈ Ioo a 1 := by
      rcases ht with ⟨ht,ht'⟩
      simp only [sign,if_true,neg_one_mul,mem_Ioo]
      constructor <;> linarith
    exact OrdFinal.ray true t _ (he hs).1 (he hs).2

end Cue.OrdPoint
