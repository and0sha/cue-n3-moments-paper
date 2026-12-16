import Cue.CrossCircle

/-! # Interpolation at a moving pole crossing an ordinary pole
If E(-j)=(-1)^j, then the two physical transforms with multiplier E(w)
cancel at the fixed point -j for every nonresonant k nearby. We apply
the maximum principle after clearing just the moving factor. -/
noncomputable section
namespace Cue.CrossCompare
open Filter Metric PrincipalPart EdgeFactors EdgeResidue SeriesMatch
open CrossCircle ResidueParameter EdgeMellin
open scoped Topology

variable {k p : ℂ} {j n : ℕ} {E : ℂ → ℂ} {f : Face} {R : ℝ}

def Q (f : Face) (n : ℕ) (E : ℂ → ℂ) (k w : ℂ) :=
  (numerator true n k w - E w * numerator false n k w) / tailProd f n k w

theorem ordinary (hk : k ∈ domain) (hE : AnalyticAt ℂ E (-↑j)) (he : E (-↑j) = (-1)^j) :
    Regular (-↑j) (fun w => transform true k w - E w * transform false k w) := by
  obtain ⟨_,hl,_⟩ := BasisMoment.expansion hk true
  obtain ⟨_,hr,_⟩ := BasisMoment.expansion hk false
  have ha := SeriesMatchAll.residue hk hl j
  have hb := SeriesMatchAll.residue hk hr j
  apply (iff_zero (PrincipalPart.sub ha (Connection.mul_residue hb hE))).mpr
  rw [he]
  exact (iff_zero (PrincipalPart.sub ha (scale hb ((-1:ℂ)^j)))).mp (OrdGlueFull.ordinary hk j)

theorem clears (hk : k ∈ domain) (hE : AnalyticAt ℂ E (-↑j)) (he : E (-↑j) = (-1)^j)
    (hr : 0 < R)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) k w ≠ 0) :
    Regular (-↑j) (Q f (j+1) E k) := by
  obtain ⟨g,hg,he'⟩ := ordinary hk hE he
  refine ⟨fun w => (w-root f k) * g w, (analyticAt_id.sub analyticAt_const).mul hg,?_⟩
  filter_upwards [SeriesFactor.formula true hk.1 (positive j),
    SeriesFactor.formula false hk.1 (positive j),he',self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)] with w hl hr' hg' hn hw
  rw [Q,hl,hr',← hg',product f,div_eq_iff (hd _ hw hn)]
  ring

theorem half {w : ℂ} (h : w ∈ closedBall (-(j:ℂ)) (1/2)) :
    0 < w.re + ((j+1:ℕ):ℝ) := by
  rw [mem_closedBall,dist_eq_norm] at h
  have ht := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h)
  simp only [Complex.sub_re,Complex.neg_re,Complex.natCast_re] at ht
  push_cast
  linarith

theorem bound (hk : -1 < k.re) (hE : AnalyticOnNhd ℂ E (closedBall (-(j:ℂ)) R))
    (hr : 0 < R) (hr' : R ≤ 1/2)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) k w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 k, ∀ w ∈ sphere (-(j:ℂ)) R, ‖Q f (j+1) E z w‖ ≤ B := by
  obtain ⟨U,B,hU,hu,_,hu'⟩ := SeriesBound.bound true hk (one j)
  obtain ⟨V,C,hV,hv,_,hv'⟩ := SeriesBound.bound false hk (one j)
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hE.continuousOn
  obtain ⟨D,hD⟩ := inverse f (j+1) (p := -↑j) (R := R) (k := k)
    (fun w hw => hd w (sphere_subset_closedBall hw)
      (dist_pos.mp (show 0 < dist w (-↑j) by rwa [mem_sphere.mp hw])))
  refine ⟨(B+A*C)*D,?_⟩
  filter_upwards [hU.mem_nhds hu,hV.mem_nhds hv,hD] with z hz hz' hi w hw
  have hs := sphere_subset_closedBall hw
  have hw' := closedBall_subset_closedBall hr' hs
  rw [Q,div_eq_mul_inv,norm_mul]
  refine mul_le_mul ?_ (hi w hw) (norm_nonneg _) ?_
  · apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (hu' z hz w hw') (mul_le_mul (hA w hs) (hv' z hz' w hw')
      (norm_nonneg _) ((norm_nonneg _).trans (hA w hs)))
  · exact add_nonneg ((norm_nonneg _).trans (hu' z hz w hw'))
      (mul_nonneg ((norm_nonneg _).trans (hA w hs)) ((norm_nonneg _).trans (hv' z hz' w hw')))

end Cue.CrossCompare
