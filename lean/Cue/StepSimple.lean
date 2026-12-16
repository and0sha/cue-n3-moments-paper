import Cue.StepMode

/-! The fourth radial coefficient has at worst a simple pole at k = 0.
The first three recurrence denominators stay nonzero. In degree four
the sole vanishing factor is the crossing with the triple root. -/
noncomputable section
namespace Cue.StepSimple
open Filter StepMode StepUniform EdgeData EdgeFactors JetBase Cone
open scoped Topology

variable {M : ℕ} {A : ℂ → ℕ → ℕ → ℂ}

def force (M : ℕ) (A : ℂ → ℕ → ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  JetRec.lower M (A z) (-w₃ z) (StepMode.radial M A z) n

def diag (n : ℕ) (z : ℂ) := ind z (-(-w₃ z + n))

theorem continuous_force (h : Uniform M A) (n : ℕ)
    (ih : ∀ m < n, ContinuousAt (fun z => StepMode.radial M A z m) 0) :
    ContinuousAt (force M A n) 0 := by
  unfold force JetRec.lower
  have cs {f : ℕ → ℂ → ℂ} {d : ℕ} (hf : ∀ i, ContinuousAt (f i) 0) :
      ContinuousAt (fun z => ∑ i ∈ Finset.range d, f i z) 0 := by
    induction d with
    | zero => simp;exact continuousAt_const
    | succ d ihd =>
      simp only [Finset.sum_range_succ]
      exact ihd.add (hf d)
  apply cs
  intro j
  apply cs
  intro m
  by_cases hm : m+1 ≤ n
  · simp only [JetRec.term,if_pos hm]
    refine (h.cont j (m+1)).continuousAt.mul (ContinuousAt.mul ?_ (ih _ (by omega)))
    unfold falling w₃
    fun_prop
  · simp only [JetRec.term,if_neg hm]
    exact continuousAt_const

theorem step (M : ℕ) (A : ℂ → ℕ → ℕ → ℂ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    StepMode.radial M A z n = -force M A n z / diag n z :=
  JetRec.step _ _ _ _ hn

theorem first (h : Uniform M A) (n : ℕ) (hn : n < 4) :
    ContinuousAt (fun z => StepMode.radial M A z n) 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : 0 < n
    · have hd : ContinuousAt (diag n) 0 := by unfold diag ind c w₃;fun_prop
      have hz : diag n 0 ≠ 0 := by interval_cases n <;> norm_num [diag,ind,c,w₃]
      simp_rw [step M A hn']
      exact (continuous_force h n (fun m hm => ih m hm (lt_trans hm hn))).neg.div hd hz
    · rw [show n = 0 by omega]
      simp only [StepMode.radial,JetRec.zero]
      exact continuousAt_const

def unitFactor (z : ℂ) := rest .triple z (w₃ z-4)

theorem collision (z : ℂ) : diag 4 z = z * unitFactor z := by
  have he : -(-w₃ z + ((4:ℕ):ℂ)) = w₃ z-4 := by push_cast;ring
  rw [diag,he,EdgeFactors.factor .triple,unitFactor]
  congr 1
  unfold root w₃ w₄
  ring

theorem bound (h : Uniform M A) :
    ∃ L : ℂ, Tendsto (fun z => z * StepMode.radial M A z 4) (𝓝[≠] 0) (𝓝 L) := by
  have hd : ContinuousAt unitFactor 0 := by
    unfold unitFactor rest
    simp only [EdgeFactors.left,EdgeFactors.right,w₂,w₃,c]
    fun_prop
  have hz : unitFactor 0 ≠ 0 := by
    norm_num [unitFactor,rest,EdgeFactors.left,EdgeFactors.right,w₂,w₃,c]
  have ht := (continuous_force h 4 (first h)).neg.div hd hz
  refine ⟨_, (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz'
  change -force M A 4 z / unitFactor z = z * StepMode.radial M A z 4
  rw [step M A (by decide : 0 < 4),collision,← mul_div_assoc,
    mul_div_mul_left _ _ (show z ≠ 0 from hz')]

end Cue.StepSimple
