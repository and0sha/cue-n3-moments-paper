import Cue.ExteriorRaw
import Cue.AbsoluteLeading

/-! # Isolated leading exponents at arbitrary parameters

An exponent is isolated here if it is neither a Taylor pole nor a
downward integer translate of either other moving exponent. The other
two progressions may meet one another. The coefficient itself may vanish. -/
noncomputable section
namespace Cue.ExteriorSeparate
open Complex Filter Set Cone EdgeFactors ExteriorCircle ExteriorMonic
open AbsoluteForm Endpoint PrincipalPart
open scoped Topology

def Isolated (f : Face) (k : ℂ) : Prop :=
  ∀ j : ℕ, root f k + j ≠ 0 ∧ root f k + j ≠ left f k ∧ root f k + j ≠ right f k

variable {k : ℂ} {f : Face}

theorem generic (hk : Nonresonant k) (f : Face) : Isolated f k := avoids f hk

theorem dominant (hk : k ∈ AbsoluteLeading.domain f) : Isolated f k := by
  intro j
  have h₁ : 0 < (root f k).re ∧ (left f k).re < (root f k).re ∧
      (right f k).re < (root f k).re := by
    cases f <;> simp only [AbsoluteLeading.domain,AbsoluteDominant.region,
      mem_setOf_eq,mem_Iio,mem_Ioo] at hk <;>
      norm_num [root,left,right,w₄,w₃,w₂] <;> constructor <;> first | linarith | constructor <;> linarith
  refine ⟨?_,?_,?_⟩
  all_goals
    intro h
    have he := congrArg re h
    simp only [add_re,natCast_re,zero_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem denominator (h : Isolated f k) : Q f k ≠ 0 := by
  have hv {v : ℂ} (he : ∀ n : ℕ, v ≠ -n) : g v ≠ 0 := inv_ne_zero (Gamma_ne_zero he)
  cases f with
  | triple =>
    rw [Q]
    apply mul_ne_zero
    · apply hv
      intro n he
      apply (h (2*n)).1
      simp only [root,w₄,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination 2*he
    apply hv
    intro n he
    apply (h n).2.2
    simp only [root,right,w₄,w₃]
    linear_combination he
  | radial =>
    rw [Q]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · apply hv
      intro n he
      apply (h n).2.2
      simp only [root,right,w₃,w₂]
      linear_combination he
    · apply hv
      intro n he
      apply (h n).1
      simp only [root,w₃]
      linear_combination he
    apply hv
    intro n he
    apply (h n).2.1
    simp only [root,left,w₃,w₄]
    linear_combination he
  | pair =>
    rw [Q]
    apply mul_ne_zero
    · apply hv
      intro n he
      apply (h n).2.1
      simp only [root,left,w₃,w₂]
      linear_combination he
    apply hv
    intro n he
    apply (h n).1
    simp only [root,w₂]
    linear_combination he

theorem others (h : Isolated f k) (j : ℕ) : other f k (root f k + j) ≠ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := h j
  have ha := (h (j+1)).1
  have hb := (h (j+2)).1
  push_cast at ha hb
  rw [← add_assoc] at ha hb
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ ha) hb)
    (sub_ne_zero.mpr h₁)) (sub_ne_zero.mpr h₂)

theorem remaining (h : Isolated f k) (n : ℕ) : tail f n k (root f k) ≠ 0 := by
  unfold tail ExteriorMonic.D
  apply mul_ne_zero (by simpa using others h 0)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [ExteriorMonic.factor f,show root f k + 1 + j = root f k + ((j+1:ℕ):ℂ) by push_cast;ring]
  apply mul_ne_zero _ (others h _)
  rw [add_sub_cancel_left]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem residue (h : Isolated f k) :
    HasResidue (ExteriorAtlas.F k) (root f k) (B f k) := by
  obtain ⟨r,hr⟩ := exists_disc f k
  obtain ⟨n,hn⟩ := exists_nat_gt (max (ExteriorStrip.bound k) (threshold k - (root f k).re))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hw : root f k ∈ window k n := show threshold k-n < (root f k).re by linarith
  have ht := (fixed f n k).analyticAt (root f k)
  have hd := remaining h n
  refine ⟨fun w => ExteriorAverage.N f k r n w / tail f n k w,
    (ExteriorAverage.analytic hr hw).div ht hd,?_,?_⟩
  · simp only [ExteriorAverage.value hr (denominator h) h₁,mul_div_cancel_left₀ _ hd]
  filter_upwards [ExteriorAtlas.cleared hr hw,mem_nhdsWithin_of_mem_nhds
    (ht.continuousAt.eventually_ne hd)] with w he hm
  rw [div_eq_iff hm,← he,ExteriorMonic.product f]
  ring

variable {R : ℝ}

theorem interval (hr : 0 < R) (h : Isolated f k) :
    HasResidue (ExteriorRaw.raw R k) (root f k) (B f k) := by
  simpa only [add_zero] using (residue h).add
    (zero_residue (ExteriorRaw.entire hr k (root f k)))

theorem regular (hr : 0 < R) (h : Isolated f k) :
    Regular (root f k) (ExteriorRaw.raw R k) ↔ P f k = 0 := by
  rw [iff_zero (interval hr h),B,div_eq_zero_iff]
  simp only [denominator h,or_false]

theorem limit (h : Isolated f k) :
    Tendsto (CompleteAbsolute.exterior f) (𝓝[≠] k) (𝓝 (B f k)) :=
  ((((analyticP f).continuous.continuousAt.div
    (analyticQ f).continuous.continuousAt (denominator h)).tendsto.mono_left
      nhdsWithin_le_nhds)).congr' (ExteriorContinuation.germs f k)

theorem physical (h : Isolated f k) {a : ℂ} :
    AbsolutePhysical.IsCoefficient f k a ↔ a = B f k := by
  have he : AbsolutePhysical.IsCoefficient f k (B f k) := ⟨_,threshold k+1,
    ExteriorAtlas.meromorphic k,fun _ => ExteriorRaw.initial,residue h⟩
  exact ⟨fun ha => AbsolutePhysical.unique ha he,fun ha => ha.symm ▸ he⟩

end Cue.ExteriorSeparate
