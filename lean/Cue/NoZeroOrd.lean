import Cue.CrossRadial

/-! # A simple pole bound obtained by varying the Mellin interpolant
Two analytic multipliers agreeing at the fixed ordinary pole preserve
its cancellation. Their difference isolates the exterior residue
multiplied by the displacement of the moving pole. -/
noncomputable section
namespace Cue.NoZeroOrd
open Filter Metric EdgeFactors EdgeResidue PrincipalPart Cone
open scoped Topology

variable {k : ℂ} {j : ℕ} {f : Face} {R : ℝ} {F : ℂ → ℂ}

theorem affine (f : Face) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z k, root f z - root f k = c * (z-k) := by
  cases f
  · exact ⟨-4,by norm_num,by intro z k;unfold root w₄;ring⟩
  · exact ⟨-3,by norm_num,by intro z k;unfold root w₃;ring⟩
  · exact ⟨-2,by norm_num,by intro z k;unfold root w₂;ring⟩

theorem simple (hk : -1 < k.re) (hp : root f k = -↑j)
    (hr : 0 < R) (hu : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    Regular k (fun z => (z-k) * amplitude false f z) := by
  obtain ⟨c,hc,hc'⟩ := affine f
  let E (w : ℂ) := (-1:ℂ)^j + (w-root f k)/c
  have hE : AnalyticAt ℂ E (-↑j) :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).div_const)
  have he : E (-↑j) = (-1)^j := by simp [E,hp]
  obtain ⟨g,hg,hg'⟩ := CrossMoving.remove (E := fun _ => (-1:ℂ)^j) hk hp
    analyticAt_const rfl hr hu hd
  obtain ⟨p,hp',hp''⟩ := CrossMoving.remove hk hp hE he hr hu hd
  refine ⟨fun z => g z - p z,hg.sub hp',?_⟩
  filter_upwards [hg',hp''] with z hz hz'
  rw [← hz,← hz',CrossMoving.defect,CrossMoving.defect]
  unfold E
  rw [hc',mul_div_cancel_left₀ _ hc]
  ring

theorem cancel (h : Regular k (fun z => (z-k)*amplitude false f z))
    (ha : AnalyticAt ℂ F k) (he : F k = 0) :
    Regular k (fun z => F z * amplitude false f z) := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨fun z => dslope F k z * g z,(SeriesStrip.next ha).mul hg,?_⟩
  filter_upwards [hg'] with z hz
  rw [← hz,← SeriesStrip.peel he z]
  ring

theorem remove (hk : -1 < k.re) (hp : root f k = -↑j)
    (hr : 0 < R) (hu : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0)
    (ha : AnalyticAt ℂ F k) (he : F k = 0) :
    Regular k (fun z => F z * amplitude false f z) :=
  cancel (simple hk hp hr hu hd) ha he

end Cue.NoZeroOrd
