import Cue.CompleteRatios
import Cue.NoZeroPole
import Cue.NoZeroTriple
import Cue.NoZeroTrig

/-! # The exterior coefficients after removing their trigonometric factors -/
noncomputable section
namespace Cue.NoZeroClear
open Filter PrincipalPart LimitPeriodic EdgeFactors EdgeResidue ResidueParameter StepRate
open Complex NoZeroTrig
open scoped Topology Real

variable {f : Face} {k : ℂ}

def A (f : Face) (k : ℂ) := T f k * amplitude false f k

theorem equation (hk : k ∈ domain) (hp : 0 < k.re) :
    den f k * A f (k-1) = num true f k * A f k := by
  rw [A,A,mul_left_comm,StepFinal.recurrence false f hk hp,← mul_assoc,NoZeroTrig.sign,mul_assoc]

theorem propagate (hk : 0 < k.re) (hh : Regular (k-1) (A f)) :
    Regular k (A f) := by
  obtain ⟨g,hg,he⟩ := hh
  have hd : Differentiable ℂ (fun z => den f z) := by cases f <;> simp only [den] <;> fun_prop
  have hn : Differentiable ℂ (fun z => num true f z) := by cases f <;> simp only [num] <;> fun_prop
  have ht : Tendsto (fun z : ℂ => z-1) (𝓝[≠] k) (𝓝[≠] (k-1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.sub continuous_const).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using fun h => hz (sub_left_inj.mp h)
  refine ⟨fun z => den f z * g (z-1) / num true f z,
    ((hd.analyticAt _).mul (hg.comp (f := fun z => z-1)
      (analyticAt_id.sub analyticAt_const))).div (hn.analyticAt _) (nz f hk),?_⟩
  filter_upwards [CrossBasic.nearby (k := k) (by linarith),ht.eventually he,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds hk)]
      with z hz hg' hp
  have hp' : 0 < z.re := hp
  rw [eq_div_iff (nz f hp'),mul_comm,← equation (f := f) hz hp',hg']

theorem clear (h : ∀ {k : ℂ}, -1 < k.re → k.re ≤ 0 → Regular k (A f)) :
    ∀ k : ℂ, -1 < k.re → Regular k (A f) := by
  intro k hk
  obtain ⟨n,hn⟩ := exists_nat_ge k.re
  induction n generalizing k with
  | zero => exact h hk (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt k.re 0 with he|he
    · exact h hk he
    apply propagate he
    apply ih
    · simp;linarith
    · simp;push_cast at hn;linarith


theorem sine (hl : -1 < k.re) (hu : k.re ≤ 0) (hn : k ≠ 0) :
    sin (π*k) ≠ 0 := by
  intro h
  obtain ⟨n,he⟩ := sin_eq_zero_iff.mp h
  rw [mul_comm] at he
  have he' := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) he
  subst k
  norm_num at hl hu
  have h₁ : (-1:ℤ) < n := by exact_mod_cast hl
  have h₂ : n ≤ 0 := by exact_mod_cast hu
  exact hn (by simp [show n = 0 by omega])

theorem divide (hl : -1 < k.re) (hu : k.re ≤ 0) (hn : k ≠ 0)
    {F H : ℂ → ℂ} (m : ℕ) (h : Regular k (fun z => F z * H z)) :
    Regular k (fun z => F z / sin (π*z)^m * H z) := by
  obtain ⟨g,hg,he⟩ := h
  have ha : AnalyticAt ℂ (fun z => sin (π*z)) k :=
    analyticAt_sin.comp (f := fun z => (π:ℂ)*z) (analyticAt_const.mul analyticAt_id)
  refine ⟨_,hg.div (ha.pow m) (pow_ne_zero _ (sine hl hu hn)),?_⟩
  filter_upwards [he] with z hz
  simp only [Pi.div_apply,Pi.pow_apply,← hz,div_mul_eq_mul_div]

end Cue.NoZeroClear
