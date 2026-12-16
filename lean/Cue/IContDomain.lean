import Cue.IContExpansion

/-! # Regular sets for the continued Mellin transform -/
noncomputable section
namespace Cue.IContDomain
open IContExpansion Complex Set Filter
open scoped Topology

def domain (m : ℕ) := {w : ℂ | -(m:ℝ) < w.re ∧ regular w}

theorem positive {w : ℂ} (hw : 0 < w.re) (m : ℕ) : w ∈ domain m := by
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],?_⟩
  intro n hn
  have he := congrArg Complex.re hn
  simp only [add_re,natCast_re,zero_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem isOpen_domain (m : ℕ) : IsOpen (domain m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have h : ∀ᶠ z in 𝓝 w, ∀ n ∈ Finset.range m, z + n ≠ (0:ℂ) := by
    refine (eventually_all_finset _).mpr ?_
    exact fun n _ => (continuousAt_id.add continuousAt_const).eventually_ne (hw.2 n)
  filter_upwards [h,continuous_re.continuousAt.eventually (lt_mem_nhds hw.1)] with z hz hzm
  refine ⟨hzm,?_⟩
  change -(m:ℝ) < z.re at hzm
  intro n hn
  rcases lt_or_ge n m with h'|h'
  · exact hz n (Finset.mem_range.mpr h') hn
  have he := congrArg Complex.re hn
  simp only [add_re,natCast_re,zero_re] at he
  linarith [Nat.cast_le (α := ℝ) |>.mpr h']

theorem off_axis {k : ℂ} (h : k.im ≠ 0) : regular k := by
  intro n he
  apply h
  simpa using congrArg Complex.im he

private theorem half (m : ℕ) (c : ℝ) (hc : c ^ 2 = 1) :
    IsPreconnected (domain m ∩ {w : ℂ | 0 ≤ c*w.im}) := by
  let u := {w : ℂ | -(m:ℝ) < w.re} ∩ {w : ℂ | 0 < c*w.im}
  have h : IsPreconnected u :=
    ((convex_halfSpace_gt reLm.isLinear (-(m:ℝ))).inter
      (convex_halfSpace_gt (c • imLm).isLinear 0)).isPreconnected
  refine h.subset_closure ?_ ?_
  · intro w hw
    have hw' : 0 < c*w.im := hw.2
    exact ⟨⟨hw.1,off_axis (by intro he; simp [he] at hw')⟩,hw'.le⟩
  intro w hw
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨w + ((c * (ε/2) : ℝ):ℂ) * I,⟨?_,?_⟩,?_⟩
  · change -(m:ℝ) < (w + ((c * (ε/2) : ℝ):ℂ) * I).re
    simpa using hw.1.1
  · change 0 < c*(w + ((c * (ε/2) : ℝ):ℂ) * I).im
    have hw' : 0 ≤ c*w.im := hw.2
    simp only [add_im,mul_I_im,ofReal_re]
    rw [mul_add,← mul_assoc,← sq,hc,one_mul]
    linarith
  · have hc' : |c| = 1 := by nlinarith [sq_abs c,abs_nonneg c]
    rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_mul,norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,hc',one_mul,abs_of_pos (by positivity)]
    linarith

theorem connected (m : ℕ) : IsPreconnected (domain m) := by
  have hm : (1:ℂ) ∈ domain m := positive (by norm_num) _
  have he : domain m = (domain m ∩ {w : ℂ | 0 ≤ 1*w.im}) ∪
      (domain m ∩ {w : ℂ | 0 ≤ -1*w.im}) := by
    ext w
    simp only [mem_union,mem_inter_iff,mem_setOf_eq,one_mul,neg_one_mul,neg_nonneg]
    exact ⟨fun h => (le_total 0 w.im).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  rw [he]
  exact IsPreconnected.union 1 ⟨hm, by norm_num⟩ ⟨hm,by norm_num⟩
    (half m 1 (by norm_num)) (half m (-1) (by norm_num))

end Cue.IContDomain
