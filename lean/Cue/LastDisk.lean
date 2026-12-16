import Cue.LastRows
import Cue.SeriesLadder

/-! # Separating two moving poles in a fixed disk -/
noncomputable section
namespace Cue.LastDisk
open Filter Metric PrincipalPart EdgeFactors EdgeResidue SeriesMatch Cone
open CrossCircle CrossCompare CrossBasic ResidueParameter EdgeMellin LimitFill Endpoint
open scoped Topology

variable {k p z u r : ℂ} {j : ℕ} {E : ℂ → ℂ} {R : ℝ}

def adjusted (j : ℕ) (E : ℂ → ℂ) (z u r w : ℂ) :=
  Q .triple (j+1) E z w - (w-w₄ z)*(r/(w-u))

theorem maximum {F : ℂ → ℂ} {B : ℝ} {w : ℂ} (hr : 0 < R)
    (ha : AnalyticOnNhd ℂ F (closedBall p R))
    (hb : ∀ x ∈ sphere p R, ‖F x‖ ≤ B)
    (hw : w ∈ closedBall p R) : ‖F w‖ ≤ B := by
  rw [← closure_ball _ hr.ne'] at ha hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ha.differentiableOn.diffContOnCl _ hw
  exact fun x hx => hb x (frontier_ball_subset_sphere hx)

theorem off (hz : z ∈ domain) (hu : p ≠ u) (hE : AnalyticAt ℂ E p)
    (hp : 0 < p.re + ((j+1:ℕ):ℝ)) (hd : tailProd .triple (j+1) z p ≠ 0) :
    AnalyticAt ℂ (adjusted j E z u r) p :=
  (((numerator_w true hz.1 hp).sub (hE.mul (numerator_w false hz.1 hp))).div
    ((diff_w .triple _ z).analyticAt _) hd).sub
    ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hu)))

theorem disk (hz : z ∈ domain) (hr : 0 < R) (hs : R ≤ 1/2)
    (hu : dist u (-↑j) < R) (hn : u ≠ -↑j)
    (hE : AnalyticOnNhd ℂ E (closedBall (-(j:ℂ)) R)) (he : E (-↑j) = (-1)^j)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → w ≠ u → tailProd .triple (j+1) z w ≠ 0)
    (hh : Regular u (fun w => transform true z w - E w * transform false z w - r/(w-u))) :
    AnalyticOnNhd ℂ (fill (adjusted j E z u r)) (closedBall (-(j:ℂ)) R) := by
  have lift (p : ℂ) (hp : dist p (-↑j) < R)
      (ha : Regular p (fun w => transform true z w - E w * transform false z w - r/(w-u))) :
      Regular p (adjusted j E z u r) := by
    obtain ⟨g,hg,hg'⟩ := ha
    have ha : ∀ x : ℂ, ∀ᶠ w in 𝓝[≠] p, w ≠ x := by
      intro x
      by_cases hx : p = x
      · subst x; exact self_mem_nhdsWithin
      exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx)
    have ht := half (closedBall_subset_closedBall hs (mem_closedBall.mpr hp.le))
    refine ⟨_,(analyticAt_id.sub (analyticAt_const (v := w₄ z))).mul hg,?_⟩
    filter_upwards [SeriesFactor.formula true hz.1 ht,SeriesFactor.formula false hz.1 ht,
      hg',ha (-↑j),ha u,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball.mpr hp))]
      with w hl hr' he' hw hw' h
    simp only [Pi.mul_apply,Pi.sub_apply,id_eq,adjusted,Q,← he',hl,hr',product .triple,root]
    field_simp [hd w h hw hw']
  intro w hw
  apply LimitFill.analytic
  by_cases h : w = u
  · subst w; exact lift _ hu hh
  by_cases h' : w = -↑j
  · subst w
    apply lift _ (by simpa)
    obtain ⟨g,hg,hg'⟩ := ordinary hz (hE _ hw) he
    refine ⟨fun w => g w - r/(w-u),hg.sub
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn.symm)),?_⟩
    exact hg'.mono fun x hx => congrArg (fun t => t-r/(x-u)) hx
  exact ⟨_,off hz h (hE w hw) (half (closedBall_subset_closedBall hs hw)) (hd _ hw h' h),
    EventuallyEq.refl _ _⟩

theorem at_root (hz : z ∈ domain) (hu : w₄ z ≠ u) (hE : AnalyticAt ℂ E (w₄ z))
    (hp : 0 < (w₄ z).re + ((j+1:ℕ):ℝ)) :
    fill (adjusted j E z u r) (w₄ z) = CrossMoving.defect .triple E z := by
  have hd := nonzero .triple (j+1) hz
  rw [equal (off hz hu hE hp hd),adjusted,sub_self,zero_mul,sub_zero,CrossMoving.defect,
    amp_eq true hz.1 (show 0 < (root .triple z).re + ((j+1:ℕ):ℝ) from hp) hd,amp_eq false hz.1 (show 0 < (root .triple z).re + ((j+1:ℕ):ℝ) from hp) hd,answer,answer,Q,sub_div,mul_div_assoc]
  rfl

end Cue.LastDisk
