import Cue.LastStrip

/-! Removing the singularities of cot(2πk) times the exterior triple amplitude. -/
noncomputable section
namespace Cue.NoZeroTriple
open Complex Filter EdgeFactors EdgeResidue Cone PrincipalPart
open scoped Topology Real

private def S (z : ℂ) := sin (2*(π*z))
private def T (z : ℂ) := cos (2*(π*z))

variable {k : ℂ}

private theorem sine (z : ℂ) : AnalyticAt ℂ S z :=
  (show Differentiable ℂ S by unfold S;fun_prop).analyticAt z

private theorem cosine (z : ℂ) : AnalyticAt ℂ T z :=
  (show Differentiable ℂ T by unfold T;fun_prop).analyticAt z

private theorem simple (hs : S k = 0) : dslope S k k ≠ 0 := by
  have hc : cos (2*(π*k)) ≠ 0 := by
    intro h
    have ht := sin_sq_add_cos_sq (2*(π*k))
    unfold S at hs
    norm_num [hs,h] at ht
  have hd : HasDerivAt S (cos (2*(π*k))*(2*π)) k := by
    simpa using (Complex.hasDerivAt_sin (2*(π*k))).comp k
      (((hasDerivAt_id' k).const_mul (π:ℂ)).const_mul 2)
  rw [dslope_same,hd.deriv]
  exact mul_ne_zero hc (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))

private theorem zero (hs : S k = 0)
    (hh : ∃ H : ℂ → ℂ, AnalyticAt ℂ H k ∧ ∀ᶠ z in 𝓝[≠] k,
      amplitude false .triple z = (z-k)*H z) :
    Regular k (fun z => T z / S z * amplitude false .triple z) := by
  obtain ⟨H,hH,he⟩ := hh
  refine ⟨_,((cosine k).div (SeriesStrip.next (sine k)) (simple hs)).mul hH,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with z hz hz'
  have hn : z-k ≠ 0 := sub_ne_zero.mpr hz'
  simp only [Pi.mul_apply,Pi.inv_apply,hz,← SeriesStrip.peel hs z,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = T z * (dslope S k z)⁻¹ * H z * ((z-k)⁻¹ * (z-k)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn,mul_one]

private theorem quarter (hs : S k ≠ 0) (ht : T k = 0)
    (hh : ∃ H : ℂ → ℂ, AnalyticAt ℂ H k ∧ ∀ᶠ z in 𝓝[≠] k,
      (z-k)*amplitude false .triple z = H z) :
    Regular k (fun z => T z / S z * amplitude false .triple z) := by
  obtain ⟨H,hH,he⟩ := hh
  refine ⟨_,((SeriesStrip.next (cosine k)).div (sine k) hs).mul hH,?_⟩
  filter_upwards [he] with z hz
  simp only [Pi.mul_apply,Pi.inv_apply,← hz,← SeriesStrip.peel ht z,div_eq_mul_inv]
  ring

private theorem locus (hk : -1 < k.re) (hu : k.re ≤ 0) (hs : S k = 0) :
    k = -1/2 ∨ k = 0 := by
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp hs
  rw [show 2*((π:ℂ)*k) = 2*k*π by ring] at hn
  have he := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
  have hr := congrArg Complex.re he
  norm_num at hr
  have h₁ : (-2:ℤ) < n := by exact_mod_cast (show (-2:ℝ) < n by linarith)
  have h₂ : n ≤ 0 := by exact_mod_cast (show (n:ℝ) ≤ 0 by linarith)
  rcases show n = -1 ∨ n = 0 by omega with rfl|rfl
  · left;push_cast at he;linear_combination he/2
  · right;push_cast at he;linear_combination he/2

theorem regular (hs : LimitDouble.Recurs false .triple) {k : ℂ}
    (hk : -1 < k.re) (hu : k.re ≤ 0) :
    Regular k (fun z => (cos (2*(π*z)) / sin (2*(π*z))) * amplitude false .triple z) := by
  by_cases h : S k = 0
  · rcases locus hk hu h with rfl|rfl
    · exact zero h (VerticalTransport.triple_half hs)
    · exact zero h (VerticalTransport.triple_zero hs)
  by_cases h₁ : k = -1/4
  · subst k
    exact quarter h (by
      rw [T,show 2*((π:ℂ)*(-1/4)) = -(π/2) by ring,cos_neg,cos_pi_div_two])
      (VerticalTransport.triple_quarter hs)
  by_cases h₂ : k = -3/4
  · subst k
    exact quarter h (by
      rw [T,show 2*((π:ℂ)*(-3/4)) = -(π/2+π) by ring,cos_neg,cos_add_pi,cos_pi_div_two,neg_zero])
      (VerticalTransport.triple_three_quarters hs)
  have h₃ : k ≠ 0 := by intro e;apply h;simp [S,e]
  have h₄ : k ≠ -1/2 := by
    intro e
    apply h
    rw [S,e,show 2*((π:ℂ)*(-1/2)) = -π by ring,sin_neg,sin_pi,neg_zero]
  have hn : ∀ n : ℕ, w₄ k + n ≠ 0 := by
    intro n he
    have hr := congrArg Complex.re he
    norm_num [w₄] at hr
    have h₅ : 5 < n := by exact_mod_cast (show (5:ℝ) < n by linarith)
    have h₆ : n ≤ 9 := by exact_mod_cast (show (n:ℝ) ≤ 9 by linarith)
    unfold w₄ at he
    rcases show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega with rfl|rfl|rfl|rfl
    · apply h₂;push_cast at he;linear_combination -he/4
    · apply h₄;push_cast at he;linear_combination -he/4
    · apply h₁;push_cast at he;linear_combination -he/4
    · apply h₃;push_cast at he;linear_combination -he/4
  have ha := LastStrip.analytic hk (LastStrip.clean hk hu h₁ h₂ h₃ 0) hn false
  exact ⟨_,((cosine k).div (sine k) h).mul ha,EventuallyEq.rfl⟩

end Cue.NoZeroTriple
