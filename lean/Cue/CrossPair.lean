import Cue.CrossCot
import Cue.CrossNatural

/-! # Removability of all parameter singularities of the pair discrepancy

Crossings at quarter-integers use the fixed Mellin circle. At natural
integers the physical moment is smooth across the wall, so its pair
coefficient vanishes and cancels the pole of the cotangent. -/
noncomputable section
namespace Cue.CrossPair
open Complex Filter EdgeFactors EdgeResidue Cone PrincipalPart Asymptotics
open scoped Real Topology

variable {k : ℂ}

theorem avoid (n j : ℕ) : w₂ n + j ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [w₂] at h'
  have e : 2*(j:ℝ) = 4*(n:ℝ)+5 := by linarith
  have e' : 2*j = 4*n+5 := by exact_mod_cast e
  omega

theorem analytic_nat (i : Bool) (n : ℕ) : AnalyticAt ℂ (amplitude i .pair) n :=
  CrossDen.regular (by rw [Complex.natCast_re];linarith [Nat.cast_nonneg (α := ℝ) n]) (avoid n) i

theorem vanish_nat (i : Bool) (n : ℕ) : amplitude i .pair n = 0 := by
  have h : ∃ c, Endpoint.HasResidue (EdgeMellin.transform i n) (root .pair n) c :=
    ⟨0,CrossNatural.no_pole i n⟩
  rw [amplitude,dif_pos h]
  exact h.choose_spec.unique (CrossNatural.no_pole i n)

def S (z : ℂ) := sin (π*z)
def T (z : ℂ) := cos (π*z)

theorem analytic_S (z : ℂ) : AnalyticAt ℂ S z :=
  analyticAt_sin.comp (f := fun x => (π:ℂ)*x) (analyticAt_const.mul analyticAt_id)

theorem analytic_T (z : ℂ) : AnalyticAt ℂ T z :=
  analyticAt_cos.comp (f := fun x => (π:ℂ)*x) (analyticAt_const.mul analyticAt_id)

theorem nat_of_sine (hk : -1 < k.re) (hs : S k = 0) : ∃ n : ℕ, k = n := by
  obtain ⟨n,hn⟩ := Complex.sin_eq_zero_iff.mp hs
  rw [mul_comm] at hn
  have he := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
  subst k
  rw [intCast_re] at hk
  have hn' : (-1:ℤ) < n := by exact_mod_cast hk
  exact ⟨n.toNat,by exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ n by omega)).symm⟩

theorem S_deriv (hs : S k = 0) : dslope S k k ≠ 0 := by
  have hc : cos (π*k) ≠ 0 := by
    intro h
    have ht := sin_sq_add_cos_sq (π*k)
    unfold S at hs
    norm_num [hs,h] at ht
  have hd : HasDerivAt S (cos (π*k)*π) k := by
    simpa using (Complex.hasDerivAt_sin (π*k)).comp k ((hasDerivAt_id' k).const_mul (π:ℂ))
  rw [dslope_same,hd.deriv]
  exact mul_ne_zero hc (ofReal_ne_zero.mpr Real.pi_ne_zero)

def fill (k z : ℂ) := amplitude true .pair z -
  -(T z) * dslope (amplitude false .pair) k z / dslope S k z

theorem fill_at (hk : -1 < k.re) (hs : S k = 0) :
    AnalyticAt ℂ (fill k) k ∧
    (fun z => amplitude true .pair z - (-cot (π*z))*amplitude false .pair z) =ᶠ[𝓝[≠] k] fill k := by
  obtain ⟨n,hn⟩ := nat_of_sine hk hs
  subst k
  have hd := SeriesStrip.next (analytic_S n)
  have ht := S_deriv hs
  refine ⟨(analytic_nat true n).sub ((((analytic_T n).neg).mul
    (SeriesStrip.next (analytic_nat false n))).div hd ht),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hd.continuousAt.eventually_ne ht)] with z hz hz'
  have he := SeriesStrip.peel hs z
  have h := SeriesStrip.peel (vanish_nat false n) z
  have hn' := sub_ne_zero.mpr (show z ≠ (n:ℂ) from hz)
  rw [fill,cot_eq_cos_div_sin,← show S z = sin (π*z) from rfl,← he,← h,T]
  field_simp

theorem regular (hk : -1 < k.re) :
    Regular k (fun z => amplitude true .pair z - (-cot (π*z))*amplitude false .pair z) := by
  by_cases hs : S k = 0
  · exact ⟨_,fill_at hk hs⟩
  by_cases hh : ∀ n : ℕ, w₂ k + n ≠ 0
  · refine ⟨_,(CrossDen.regular hk hh true).sub
      ((((analytic_T k).div (analytic_S k) hs).neg).mul (CrossDen.regular hk hh false)),?_⟩
    filter_upwards with z
    simp only [cot_eq_cos_div_sin,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.div_apply,S,T]
  push Not at hh
  obtain ⟨n,h⟩ := hh
  exact CrossCot.remove hk (eq_neg_of_add_eq_zero_left h)

theorem zero : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
    amplitude true .pair =ᶠ[𝓝[≠] 0] F :=
  ⟨_,by simpa using analytic_nat true 0,by simpa using vanish_nat true 0,EventuallyEq.rfl⟩

theorem defect_zero (h : amplitude false .pair =O[𝓝[≠] (0:ℂ)] (fun z : ℂ => z^2)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
    (fun z => amplitude true .pair z - (-cot (π*z))*amplitude false .pair z) =ᶠ[𝓝[≠] 0] F := by
  have hs := fill_at (k := 0) (by norm_num) (by simp [S])
  have he (i : Bool) : amplitude i .pair 0 = 0 := by simpa using vanish_nat i 0
  have h' : amplitude false .pair =O[𝓝 (0:ℂ)] (fun z : ℂ => z^2) := by
    obtain ⟨C,hC,hc⟩ := isBigO_iff'.mp h
    apply IsBigO.of_bound C
    filter_upwards [eventually_nhdsWithin_iff.mp hc] with z hz
    by_cases hn : z = 0
    · simp [hn,he]
    exact hz hn
  have hd : HasDerivAt (amplitude false .pair) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [he] using h'.trans_isLittleO (isLittleO_pow_pow (show 1 < 2 by decide))
  exact ⟨_,hs.1,by simp [fill,he,dslope_same,hd.deriv],hs.2⟩

end Cue.CrossPair
