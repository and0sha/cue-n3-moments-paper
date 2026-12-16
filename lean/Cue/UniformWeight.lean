import Cue.UniformTest

/-! Joint continuity of the integrated Weyl weight on compact boxes
inside the initial right half-plane, including both critical radii. -/
noncomputable section
namespace Cue.UniformWeight

open ZeroLocus Torus Set Filter MeasureTheory

theorem continuous {K : Set ℂ} (hK : IsCompact K) (h : ∀ z ∈ K, 0 < z.re) (l r : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => integrate (weight p.1) p.2) (K ×ˢ Icc l r) := by
  let H := K ×ˢ Icc l r
  let F (z : (ℂ × ℝ) × Angles) := weight z.1.1 (z.1.2,z.2)
  have hf : ContinuousOn F (H ×ˢ cube) := by
    let b : (ℂ × ℝ) × Angles → ℝ := fun z => Complex.normSq (A (z.1.2,z.2))
    have hp : Continuous (fun z : (ℂ × ℝ) × Angles => (z.1.2,z.2)) :=
      continuous_fst.snd.prodMk continuous_snd
    have hb : Continuous b :=
      Complex.continuous_normSq.comp ((smooth_A (n := 1)).continuous.comp hp)
    have hw : Continuous (fun p : Point => Δ p^2 / e₃ p^2) :=
      ((smooth_Δ (n := 1)).continuous.pow _).div ((smooth_e₃ (n := 1)).continuous.pow _)
        fun p => pow_ne_zero _ (e₃_ne p)
    simp only [F,weight,Complex.mul_conj]
    apply ContinuousOn.mul (hw.comp hp).continuousOn
    intro z hz
    exact ((Complex.continuousAt_ofReal_cpow (b z) z.1.1 (.inl (h z.1.1 hz.1.1))).comp
      (f := fun z => (b z,z.1.1)) (hb.prodMk continuous_fst.fst).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := ((hK.prod isCompact_Icc).prod cube_compact).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (F := fun z a => F (z,a)) (bound := fun _ => C)
  · intro z hz
    exact (ContinuousOn.integrableOn_compact cube_compact
      (hf.comp (f := fun a => (z,a)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ha => ⟨hz,ha⟩))).aestronglyMeasurable
  · intro z hz
    filter_upwards [ae_restrict_mem cube_compact.measurableSet] with a ha
    exact hC (z,a) ⟨hz,ha⟩
  · exact integrableOn_const cube_compact.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem cube_compact.measurableSet] with a ha
    exact hf.comp (f := fun z => (z,a)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨hz,ha⟩)

end Cue.UniformWeight
