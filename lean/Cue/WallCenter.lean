import Cue.WallJoined

/-! # Centering the three angular variables at the wall
The branch cut removes only null sets. No continuity or pointwise
boundedness of the power at a collision is used. -/
noncomputable section
namespace Cue.WallCenter
open WallCut WallSmooth WallPhysical MeasureTheory Filter Set Torus Physical
open ZeroLocus hiding B D weight
open scoped Topology ContDiff Real ENNReal

def arc : Set ℝ := Ioo (-π) π
def pos : Set ℝ := Icc 0 (2*π)
def block := arc ×ˢ (arc ×ˢ arc)
def wrap (t : ℝ) := if t < 0 then t+2*π else t
def coord (f : ℝ → ℝ) (a : Angles) := (f a.1,f a.2.1,f a.2.2)

theorem measurable : Measurable wrap :=
  Measurable.ite measurableSet_Iio (measurable_id.add_const _) measurable_id

theorem cut_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt wrap 1 t := by
  rcases ht.lt_or_gt with h|h
  · apply ((hasDerivAt_id' t).add_const (2*π)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [wrap,hx]
  · apply (hasDerivAt_id' t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    simp [wrap,not_lt.mpr (le_of_lt hx)]

theorem wrap_inj : InjOn wrap arc := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ he
  unfold wrap at he
  split_ifs at he <;> linarith

theorem wrap_image : wrap '' (arc \ {0}) = Ioo 0 (2*π) \ {π} := by
  ext x
  simp only [Set.mem_image,mem_diff,arc,mem_Ioo,mem_singleton_iff]
  constructor
  · rintro ⟨y,⟨⟨hy,hy'⟩,hn⟩,rfl⟩
    unfold wrap
    rcases lt_or_gt_of_ne hn with hx|hx <;> split_ifs <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
  · rintro ⟨⟨hx,hx'⟩,hn⟩
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨x,⟨⟨by linarith,h⟩,hx.ne'⟩,if_neg hx.not_gt⟩
    · refine ⟨x-2*π,⟨⟨by linarith,by linarith⟩,by linarith⟩,?_⟩
      rw [wrap,if_pos (by linarith : x-2*π < 0)]
      ring

theorem diff_point (S : Set ℝ) (x : ℝ) : (S \ {x} : Set ℝ) =ᶠ[ae volume] S := by
  have hn : ∀ᵐ y : ℝ, y ≠ x := by rw [ae_iff]; simp
  filter_upwards [hn] with y h
  change (y ∈ S ∧ y ∉ ({x} : Set ℝ)) = (y ∈ S)
  simp [h]

theorem preserve : MeasurePreserving wrap (volume.restrict arc) (volume.restrict pos) := by
  refine ⟨measurable,?_⟩
  ext s hs
  rw [Measure.map_apply measurable hs,← lintegral_indicator_one (measurable hs),
    ← lintegral_indicator_one hs]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (show MeasurableSet (arc \ {0}) from measurableSet_Ioo.diff (measurableSet_singleton _))
    (f := wrap) (f' := fun _ => 1) (fun x hx => (cut_deriv hx.2).hasDerivWithinAt)
    (wrap_inj.mono diff_subset) (s.indicator 1)
  rw [wrap_image,Measure.restrict_congr_set (diff_point _ π),Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_congr_set (diff_point _ 0)] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr
  intro x
  by_cases hx : wrap x ∈ s <;> simp [hx]

theorem prod (s : Set ℝ) : volume.restrict (s ×ˢ (s ×ˢ s)) =
    (volume.restrict s).prod ((volume.restrict s).prod (volume.restrict s)) := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_restrict,Measure.prod_restrict]

theorem cube_eq : cube = pos ×ˢ (pos ×ˢ pos) := by
  unfold cube pos
  rw [Icc_prod_Icc,Icc_prod_Icc]
  rfl

theorem three : MeasurePreserving (coord wrap) (volume.restrict block) (volume.restrict cube) := by
  rw [block,cube_eq,prod,prod]
  exact preserve.prod (preserve.prod preserve)

theorem unit_wrap (t : ℝ) : x 0 (wrap t) = x 0 t := by
  unfold wrap
  split_ifs <;> simp [x_periodic]

theorem triple_wrap (h : ℝ) (a : Angles) : triple h (coord wrap a) = triple h a := by
  simp only [triple,coord,bump,chord,PairChart.unit,unit_wrap]

theorem pair_wrap (h : ℝ) (a : Angles) : pair h (coord wrap a) = pair h a := by
  simp only [pair,coord,bump,chord,PairChart.unit,unit_wrap]

theorem weight_wrap (k : ℂ) (s : ℝ) (a : Angles) :
    weight k s (coord wrap a) = weight k s a := by
  have he : Λ (coord wrap a) = Λ a := by
    funext z
    simp only [Λ,x₁,x₂,x₃,coord,unit_wrap]
  simp only [weight,WeylAE.B,he]
  simp only [WeylAE.D,Δ,x₁,x₂,x₃,coord,unit_wrap]

def kernel (f : Angles → ℝ) (k : ℂ) (s : ℝ) (a : Angles) :=
  weight k s a * (f a:ℂ)

theorem centered {k : ℂ} {s : ℝ} {f : Angles → ℝ}
    (hf : Continuous f) (hp : ∀ a, f (coord wrap a) = f a)
    (hi : IntegrableOn (weight k s) cube) :
    IntegrableOn (kernel f k s) block ∧
    moment f k s = normFactor * ∫ a in block, kernel f k s a := by
  have hn : Integrable (kernel f k s) (volume.restrict cube) := integrable hi hf
  have hh : kernel f k s ∘ coord wrap = kernel f k s := by
    funext a
    simp only [Function.comp_apply,kernel,hp,weight_wrap]
  have h := three.integrable_comp_of_integrable hn
  rw [hh] at h
  refine ⟨h,congrArg (normFactor * ·) ?_⟩
  have ha : AEStronglyMeasurable (kernel f k s) ((volume.restrict block).map (coord wrap)) := by
    rw [three.map_eq]
    exact hn.aestronglyMeasurable
  have he := integral_map three.measurable.aemeasurable ha
  rw [three.map_eq] at he
  exact he.trans (congrArg (fun g => ∫ x in block, g x) hh)

end Cue.WallCenter
