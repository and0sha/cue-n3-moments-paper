import Cue.WallSmooth

/-! # Summing the three pair charts
The cyclic permutation of angles preserves both measure and density.
The physical moment splits before taking its Mellin transform. -/
noncomputable section
namespace Cue.WallPhysical
open WallCut WallSmooth MeasureTheory Filter Set Torus Physical Complex WeylAE
open ZeroLocus hiding B D weight
open scoped Topology ContDiff

theorem measure : MeasurePreserving rot volume volume := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
  exact (measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap

theorem embedded : MeasurableEmbedding rot :=
  MeasurableEquiv.prodAssoc.measurableEmbedding.comp MeasurableEquiv.prodComm.measurableEmbedding

theorem preimage : rot ⁻¹' cube = cube := by
  ext a
  change ((0 ≤ a.2.1 ∧ 0 ≤ a.2.2 ∧ 0 ≤ a.1) ∧ (a.2.1 ≤ 2*Real.pi ∧
    a.2.2 ≤ 2*Real.pi ∧ a.1 ≤ 2*Real.pi)) ↔ ((0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2) ∧
      (a.1 ≤ 2*Real.pi ∧ a.2.1 ≤ 2*Real.pi ∧ a.2.2 ≤ 2*Real.pi))
  tauto

theorem rotate_weight (k : ℂ) (s : ℝ) (a : Angles) : weight k s (rot a) = weight k s a := by
  have hc : cubic (rot a) = cubic a := by
    funext z
    simp only [rot,cubic,x₁,x₂,x₃]
    ring
  have hd : Δ (0,rot a) = Δ (0,a) := by
    simp only [rot,Δ,x₁,x₂,x₃]
    ring
  simp only [weight,B,D,deriv_norm,hc,hd]

theorem rotate_moment (f : Angles → ℝ) (k : ℂ) (s : ℝ) :
    moment (f ∘ rot) k s = moment f k s := by
  have he := measure.setIntegral_preimage_emb embedded
    (fun a => weight k s a * (f a:ℂ)) cube
  simp only [preimage,rotate_weight] at he
  exact congrArg (normFactor * ·) he

variable {k : ℂ} {h s : ℝ}

theorem integrable (hi : IntegrableOn (weight k s) cube)
    {f : Angles → ℝ} (hf : Continuous f) :
    IntegrableOn (fun a => weight k s a * (f a:ℂ)) cube :=
  hi.mul_continuousOn (continuous_ofReal.comp hf).continuousOn cube_compact

theorem assemble (h : ℝ) (hi : IntegrableOn (weight k s) cube) :
    original k s = moment (triple h) k s + 3 * moment (pair h) k s + moment (regular h) k s := by
  have ht := integrable hi (smooth_triple h).continuous
  have hp := integrable hi (smooth_pair h).continuous
  have hp' := integrable hi ((smooth_pair h).comp smooth_rot).continuous
  have hp'' := integrable hi (((smooth_pair h).comp smooth_rot).comp smooth_rot).continuous
  have hr := integrable hi (smooth_regular h).continuous
  calc
    _ = moment (triple h) k s + moment (pair h) k s + moment (pair h ∘ rot) k s +
        moment ((pair h ∘ rot) ∘ rot) k s + moment (regular h) k s := by
      unfold moment
      erw [← mul_add,← mul_add,← mul_add,← mul_add,← integral_add ht hp,
        ← integral_add (ht.add hp) hp',← integral_add ((ht.add hp).add hp') hp'',
        ← integral_add (((ht.add hp).add hp').add hp'') hr]
      change normFactor * (∫ a in cube, weight k s a) = _
      congr 1
      apply setIntegral_congr_fun cube_compact.measurableSet
      intro a _
      simp only [Pi.add_apply,Function.comp_apply,← mul_add,← ofReal_add,partition,ofReal_one,mul_one]
    _ = _ := by simp only [rotate_moment]; ring

theorem good (h : ℝ) (hk : -1 < k.re) (hs : Good s) :
    original k s = moment (triple h) k s + 3 * moment (pair h) k s + moment (regular h) k s :=
  assemble h (hs k hk).1

theorem right (h : ℝ) (k : ℂ) (hs : 1 < s) :
    original k s = moment (triple h) k s + 3 * moment (pair h) k s + moment (regular h) k s := by
  have ht := original_integrable (k := k) (t := -Real.log s) (.inr (neg_neg_of_pos (Real.log_pos hs)))
  rw [neg_neg,Real.exp_log (by linarith)] at ht
  exact assemble h ht

/-- A common full-measure set in the wall coordinate works for all
complex exponents in the half-plane and all angular cutoff sizes. -/
theorem almost_good (i : Bool) :
    ∀ᵐ t : ℝ, 1 + ResiduePhysical.sign i * t > 0 → Good (1 + ResiduePhysical.sign i * t) := by
  have he := (ae_restrict_iff' measurableSet_Ioi).mp WeylAE.almost
  have hn := ae_iff.mp he
  let σ := ResiduePhysical.sign i
  let f (s : ℝ) := σ * (s-1)
  have hd : Differentiable ℝ f := by unfold f; fun_prop
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn hn
  rw [ae_iff]
  apply measure_mono_null _ hi
  intro t ht
  refine ⟨1 + σ*t,ht,?_⟩
  cases i <;> simp [f,σ,ResiduePhysical.sign]

theorem ae_assemble (i : Bool) (h : ℝ) (hk : -1 < k.re) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      let s := 1 + ResiduePhysical.sign i*t
      ResiduePhysical.physical i WeylCutoff.χ k t =
        WeylCutoff.χ t * (moment (triple h) k s + 3 * moment (pair h) k s +
          moment (regular h) k s) := by
  filter_upwards [ae_restrict_of_ae (almost_good i),ae_restrict_mem measurableSet_Ioi] with t ht ht'
  by_cases hc : 1/2 ≤ t
  · simp [ResiduePhysical.physical,Strip.physical,WeylCutoff.away hc]
  have hs : 0 < 1 + ResiduePhysical.sign i * t := by
    have ht'' : 0 < t := ht'
    cases i <;> norm_num [ResiduePhysical.sign] <;> linarith
  exact congrArg (WeylCutoff.χ t * ·) (good h hk (ht hs))

end Cue.WallPhysical
