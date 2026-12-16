import Cue.StepTable
import Cue.SharpShift

/-! Inverting s to u and removing the gauge without changing the leading amplitudes. -/
noncomputable section
namespace Cue.StepRaw
open StepTable EdgeFactors ResiduePhysical ResidueParameter Frobenius Filter Set Cone WeakShift
open scoped ContDiff Topology

def D := -(6 * (2 * (Real.pi:ℂ))^3)⁻¹
theorem D_ne : D ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))

def U (x : ℝ) := 1 + Real.smoothTransition (2-16*x^2) * x

theorem smooth : ContDiff ℝ ∞ U :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))).mul contDiff_id)

theorem near : U =ᶠ[𝓝 0] fun x => 1+x := by
  filter_upwards [(show Continuous (fun x : ℝ => 2-16*x^2) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1 < 2-16*(0:ℝ)^2))] with x hx
  simp [U,Real.smoothTransition.one_of_one_le (show 1 ≤ 2-16*x^2 from le_of_lt hx)]

theorem pos (x : ℝ) : 0 < U x := by
  by_cases h : x ≤ -1
  · simp [U,Real.smoothTransition.zero_of_nonpos (show 2-16*x^2 ≤ 0 by nlinarith)]
  unfold U
  by_cases hx : x < 0
  · nlinarith [mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one (2-16*x^2)) hx.le]
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (Real.smoothTransition.nonneg _) (le_of_not_gt hx))

def read (e : Expansion) : Slot → ℝ → ℂ
  | none => e.F₀
  | some f => SeriesTranslate.entry e f
def change (e : Expansion) (k : ℂ) (i : Bool) (s : Slot) (x : ℝ) :=
  (U x : ℂ)^(2*k) * (((U x)⁻¹:ℝ):ℂ)^a k s * read e s (τ i*x*(U x)⁻¹)

theorem good (e : Expansion) (k : ℂ) (i : Bool) : Smooth (change e k i) := by
  intro s
  have h : ContDiff ℝ ∞ (read e s) := by
    rcases s with _|(_|_|_)
    · exact e.h₀
    · exact e.h₄
    · exact e.h₃
    · exact e.h₂
  have hu := smooth.inv (fun x => (pos x).ne')
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (((BasisModes.power _ (pos x)).comp x smooth.contDiffAt).mul
    ((BasisModes.power _ (inv_pos.mpr (pos x))).comp x hu.contDiffAt)).mul
    (h.comp ((contDiff_const.mul contDiff_id).mul hu)).contDiffAt

def L (i : Bool) (t : ℝ) := Real.log (1+X i t)

theorem norm (k : ℂ) (x : ℝ) (hx : 0 < x) :
    D * raw k (Real.log x) = (x:ℂ)^(2*k) * Physical.original k x⁻¹ := by
  have h := (Haar.moment_eq_weight (Real.log x) k).symm.trans (Physical.moment_eq k _)
  rw [Real.exp_neg,Real.exp_log hx] at h
  apply mul_left_cancel₀ (show (9:ℂ)^(-k) ≠ 0 from Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
  unfold D raw
  linear_combination h

theorem original {k : ℂ} (hk : k ∈ domain) (i : Bool) :
    ∃ c : Table, Smooth c ∧ (∀ f, c (some f) 0 = EdgeResidue.amplitude i f k) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), D * raw k (L i t) = total i k c t := by
  obtain ⟨e,he,_,h₄,h₃,h₂⟩ := BasisMoment.expansion hk i
  refine ⟨change e k i,good _ _ _,fun f => ?_,?_⟩
  · cases f <;> simp [change,U,read,SeriesTranslate.entry,h₄,h₃,h₂]
  have hx : Tendsto (X i) (𝓝[>] 0) (𝓝 0) := by
    simpa [X] using ((continuous_const.mul continuous_id :
      Continuous (X i)).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hq : Tendsto (fun t => t*(U (X i t))⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_right nhdsWithin_le_nhds).mul
        ((smooth.continuous.tendsto _).comp hx |>.inv₀ (pos _).ne')
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_pos ht (inv_pos.mpr (pos _))
  filter_upwards [hq.eventually he,hq.eventually (Ioc_mem_nhdsGT zero_lt_one),
    hx.eventually near,self_mem_nhdsWithin] with t ht hm hu hp
  have hx' : 1 + sign i * (t*(U (X i t))⁻¹) = (U (X i t))⁻¹ := by
    field_simp [(pos (X i t)).ne']
    rw [hu,X,τ];ring
  change t*(U (X i t))⁻¹ ∈ Ioc (0:ℝ) 1 at hm
  rw [hx'] at ht
  rw [L,← hu,norm k _ (pos _),ht]
  have hd : τ i * X i t = t := by cases i <;> simp [τ,X,sign]
  simp only [total,combine,change,read,a,root,SeriesTranslate.entry,hd,
    Expansion.physical,mode,indicator_of_mem hm,neg_zero,Complex.cpow_zero,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (show 0 ≤ t from le_of_lt hp)
      (inv_nonneg.mpr (pos _).le)]
  ring

end Cue.StepRaw
