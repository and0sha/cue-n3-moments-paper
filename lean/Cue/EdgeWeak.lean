import Cue.EdgeTranspose

/-! # Passing to the endpoint in the weak differential equation
The cutoff is removed by dominated convergence for Re z > 0, using
the absolute integrability in ds established in WeylStrip. -/
noncomputable section
namespace Cue.EdgeWeak
open EdgeForm EdgeSeq EdgeTranspose ResiduePhysical Filter MeasureTheory Set
open scoped ContDiff Topology

def endpt (i : Bool) := 1 + sign i * (3/4)
def l (i : Bool) := min 1 (endpt i)
def r (i : Bool) := max 1 (endpt i)
def I (i : Bool) := Ioo (l i) (r i)
def M (i : Bool) (k z : ℂ) (f : ℝ → ℂ) :=
  ∫ s in I i, Physical.original k s * (weight (sign i) z s * f s)

variable {i : Bool} {k z : ℂ} {f : ℝ → ℂ}

theorem pos (i : Bool) : 0 < l i := by cases i <;> norm_num [l,endpt,sign]
theorem le (i : Bool) : l i ≤ r i := min_le_max

theorem inside {s : ℝ} (hs : s ∈ I i) : 0 < t (sign i) s ∧ t (sign i) s < 1 := by
  cases i <;> norm_num [I,l,r,endpt,t,sign] at hs ⊢ <;> constructor <;> linarith

theorem ae (i : Bool) : ∀ᵐ s ∂volume.restrict (I i), s ∈ I i :=
  ae_restrict_mem measurableSet_Ioo

theorem base (i : Bool) (hk : -1 < k.re) : IntegrableOn (Physical.original k) (I i) := by
  have h : IntegrableOn (Physical.original k) (Icc (l i) (r i)) := by
    simpa using (WeylStrip.physical (pos i) (le i) hk (continuous_const (y := (1:ℂ)))).1
  exact h.mono_set Ioo_subset_Icc_self

theorem wcont (i : Bool) (z : ℂ) :
    ContinuousOn (weight (sign i) z) (I i) :=
  fun _ hs => (smooth_weight z (inside hs).1).continuousAt.continuousWithinAt

theorem wle {s : ℝ} (hs : s ∈ I i) (hz : 0 < z.re) :
    ‖weight (sign i) z s‖ ≤ 1 := by
  obtain ⟨h,h'⟩ := inside hs
  rw [weight,Complex.norm_cpow_eq_rpow_re_of_pos h]
  exact Real.rpow_le_one h.le h'.le hz.le

theorem meas (i : Bool) (hk : -1 < k.re) (z : ℂ) (hf : Continuous f) :
    AEStronglyMeasurable (fun s => Physical.original k s * (weight (sign i) z s * f s))
      (volume.restrict (I i)) :=
  (base i hk).aestronglyMeasurable.mul
    (((wcont i z).mul hf.continuousOn).aestronglyMeasurable measurableSet_Ioo)

theorem cut_zero (hk : -1 < k.re) (hz : 0 < z.re)
    (hf : ContDiff ℝ ∞ f) (he : f =ᶠ[𝓝 (endpt i)] 0) (n : ℕ) :
    M i k z (applyOp k z (fun s => cut (sign i) n s * f s)) = 0 := by
  have h1 : test (sign i) z f n =ᶠ[𝓝 1] 0 := zero _ _ _ _ (by simp [t])
  have h2 : test (sign i) z f n =ᶠ[𝓝 (endpt i)] 0 := by
    filter_upwards [he] with s hs
    simp [test,show f s = 0 from hs]
  have hφ : TestFamily.Test (l i) (r i) (test (sign i) z f n) := by
    refine ⟨smooth_test _ _ hf _,?_⟩
    rcases le_total 1 (endpt i) with h|h
    · rw [l,r,min_eq_left h,max_eq_right h]; exact ⟨h1,h2⟩
    · rw [l,r,min_eq_right h,max_eq_left h]; exact ⟨h2,h1⟩
  have hz0 := WeylStrip.eq32 (pos i) (le i) hk hφ
  rw [intervalIntegral.integral_of_le (le i),integral_Ioc_eq_integral_Ioo] at hz0
  refine Eq.trans ?_ hz0
  apply integral_congr_ae
  filter_upwards [ae i] with s hs
  unfold test
  rw [op k (show z ≠ 0 by intro h; simp [h] at hz) (inside hs).1
    (((seq_cut _).smooth.2 n).mul hf)]

theorem weak (hk : -1 < k.re) (hz : 0 < z.re)
    (hf : ContDiff ℝ ∞ f) (he : f =ᶠ[𝓝 (endpt i)] 0) :
    M i k z (applyOp k z f) = 0 := by
  let G (n : ℕ) := applyOp k z (fun s => cut (sign i) n s * f s)
  have hh : Seq (sign i) G (applyOp k z f) := by
    simpa only [one_mul] using ((seq_cut (sign i)).mul (.const hf)).operator k z
  obtain ⟨C,hC⟩ := hh.bound (isCompact_Icc (a := l i) (b := r i))
  have hlim : Tendsto (fun n => M i k z (G n)) atTop (𝓝 (M i k z (applyOp k z f))) := by
    apply tendsto_integral_of_dominated_convergence (fun s => ‖Physical.original k s‖*C)
      (fun n => meas i hk z (hh.smooth.2 n).continuous) ((base i hk).norm.mul_const C) _
    · filter_upwards [ae i] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hh.limit (inside hs).1] with n hn
      rw [hn]
    · intro n
      filter_upwards [ae i] with s hs
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (wle hs hz)).trans
        (hC n s (Ioo_subset_Icc_self hs) (inside hs).1.le)) (norm_nonneg _)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (cut_zero hk hz hf he n).symm))

end Cue.EdgeWeak
