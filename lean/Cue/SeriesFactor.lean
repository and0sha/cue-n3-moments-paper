import Cue.EdgeSimple

/-! # Ordinary factors of the shifted Mellin denominator

At -j with j < 3 exactly j+1 factors occur, even though the eventual
pole will be simple. Keep both divisibility and the analytic inverse. -/
noncomputable section
namespace Cue.SeriesFactor
open Filter EdgeOrder EdgeData Cone ResidueParameter EdgeMellin EdgeResidue EdgeRec
open scoped Topology

variable {p k a : ℂ} {m n j : ℕ} {D E : ℂ → ℂ}

def Factor (p : ℂ) (m : ℕ) (D : ℂ → ℂ) :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ∀ w, D w = (w-p)^m * H w

theorem Factor.mul (h : Factor p m D) (h' : Factor p n E) :
    Factor p (m+n) (fun w => D w * E w) := by
  obtain ⟨F,hf,he⟩ := h
  obtain ⟨G,hg,he'⟩ := h'
  refine ⟨_,hf.mul hg,fun w => ?_⟩
  simp only [Pi.mul_apply,pow_add,he,he']
  ring

theorem Factor.unit (h : AnalyticAt ℂ D p) : Factor p 0 D :=
  ⟨_,h,fun _ => by simp⟩

theorem analytic_row (p a : ℂ) (s : Finset ℕ) :
    AnalyticAt ℂ (fun w => ∏ j ∈ s, (w + j - a)) p := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const).mul ih

theorem row_factor (hj : j < n) (he : p+j = a) : Factor p 1 (row a n) := by
  refine ⟨_,analytic_row p a ((Finset.range n).erase j),fun w => ?_⟩
  rw [row,← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj),pow_one,
    show w+j-a = w-p by rw [← he];ring]

def Dk (k : ℂ) (j : ℕ) (w : ℂ) := CommonDen.denom (ind k) (j+1+1) (w-1)

theorem factor (k : ℂ) (hj : j < 3) : Factor (-↑j) (j+1) (Dk k j) := by
  let n := j+1+1
  let p := -(j:ℂ)
  have h₀ : Factor p 1 (row 0 n) := row_factor (j := j) (by unfold n;omega) (by simp [p])
  have h₁ : Factor p (if 1 ≤ j then 1 else 0) (row (-1) n) := by
    split
    · rename_i h
      exact row_factor (j := j-1) (by unfold n;omega)
        (by rw [Nat.cast_sub h];simp [p];ring)
    exact .unit (analytic_row _ _ _)
  have h₂ : Factor p (if 2 ≤ j then 1 else 0) (row (-2) n) := by
    split
    · rename_i h
      exact row_factor (j := j-2) (by unfold n;omega)
        (by rw [Nat.cast_sub h];simp [p];ring)
    exact .unit (analytic_row _ _ _)
  have hc : Factor p 0 (fun _ => (2*c k)^n) := .unit analyticAt_const
  have h (a : ℂ) : Factor p 0 (row a n) := .unit (analytic_row _ _ _)
  rw [show j+1 = 0+1+(if 1 ≤ j then 1 else 0)+(if 2 ≤ j then 1 else 0)+0+0+0 by split_ifs <;> omega]
  unfold Factor
  simp only [Dk,denominator]
  exact (((((hc.mul h₀).mul h₁).mul h₂).mul (h _)).mul (h _)).mul (h _)

theorem clears (hk : k ∈ domain) {l : ℕ} (hl : l < 3) :
    Cancels (-↑l) (l+1) (Dk k l) := by
  rw [show l+1 = 0+1+(if 1 ≤ l then 1 else 0)+(if 2 ≤ l then 1 else 0)+0+0+0 by split_ifs <;> omega]
  refine combine hk.1 (p := -↑l) (m₀ := 1) (m₁ := if 1 ≤ l then 1 else 0)
    (m₂ := if 2 ≤ l then 1 else 0) (m₄ := 0) (m₃ := 0) (mₚ := 0)
    (fun _ _ => by decide) ?_ ?_ ?_ ?_ ?_ (l+1+1)
  · intro j hj
    have hr := congrArg Complex.re hj
    norm_num at hr
    have hl' : (1:ℝ) ≤ l := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simp [show 1 ≤ l by exact_mod_cast hl']
  · intro j hj
    have hr := congrArg Complex.re hj
    norm_num at hr
    have hl' : (2:ℝ) ≤ l := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simp [show 2 ≤ l by exact_mod_cast hl']
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).1 _).elim
    push_cast
    linear_combination -hj
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).2.1 _).elim
    push_cast
    linear_combination -hj
  · intro j hj
    apply ((avoid_taylor hk.2 ((j:ℤ)-l)).2.2 _).elim
    push_cast
    linear_combination -hj


theorem formula (i : Bool) (hk : -1 < k.re) (hn' : 0 < p.re + n) :
    ∀ᶠ w in 𝓝[≠] p, numerator i n k w =
      CommonDen.denom (ind k) (n+1) (w-1) * transform i k w := by
  have hp : ∀ᶠ w in 𝓝 p, 0 < w.re + (n:ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hn'
  have ht : Tendsto (fun w : ℂ => w-1) (𝓝[≠] p) (𝓝[≠] (p-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.sub continuousAt_const).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun e => hw (by simpa using congrArg (fun t : ℂ => t+1) e)
  have ha := CommonDen.punctured (ind k) (entire k) (nz hk (by norm_num)) (n+1) (p-1)
  filter_upwards [ht.eventually ha,mem_nhdsWithin_of_mem_nhds hp] with w hw hx
  have h' := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) (n+1) (w-1)
    (by rw [Complex.sub_re,Complex.one_re];push_cast;linarith) hw
  exact h'.symm

end Cue.SeriesFactor
