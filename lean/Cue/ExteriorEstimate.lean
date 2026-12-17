import Cue.ExteriorTests

/-! # Uniform bounds for a shifted numerator on compact parameter sets -/
noncomputable section
namespace Cue.ExteriorEstimate
open Complex MeasureTheory Set EdgeWeak EdgeTranspose ResiduePhysical EdgeResidue
open ExteriorStrip EdgeMellin EdgeFactors ExteriorTests
open scoped Topology

def move (f : Face) (k w z : ℂ) := w + (root f z - root f k)

theorem center (f : Face) (k w : ℂ) : move f k w k = w := by simp [move]

theorem slope (f : Face) (k w : ℂ) : Differentiable ℂ (move f k w) :=
  ((diff_root f).sub_const _).const_add _

theorem joint (f : Face) (k : ℂ) :
    Continuous (fun x : Point => move f k x.2 x.1 - 1) :=
  (continuous_snd.add (((diff_root f).continuous.comp continuous_fst).sub
    continuous_const)).sub continuous_const

variable {k w z : ℂ} {b c : ℝ} {f : Face} {n : ℕ}

theorem majorant (hb : b < -9/2) (hc : 0 ≤ c) :
    ∃ m : ℝ → ℝ, IntegrableOn m (I false) ∧
      ∀ z ∈ strip b c, ∀ v : ℂ, -(4*b+9) < v.re → ∀ s ∈ I false,
        ‖Physical.original z s * weight (sign false) v s‖ ≤ m s := by
  have h₀ := base false (k := ((0:ℝ):ℂ)) (by norm_num)
  have h₂ := base false (k := (c:ℂ)) (by rw [ofReal_re];linarith)
  have h₁ := FirstWeight.integrable hb
  refine ⟨fun s => ‖FirstWeight.scaled b s‖ + ‖Physical.original c s‖ +
    ‖Physical.original (0:ℝ) s‖,(h₁.norm.add h₂.norm).add h₀.norm,?_⟩
  intro z hz v hv s hs
  have he : ‖weight (sign false) v s‖ ≤ ‖weight (sign false) (-(4*(b:ℂ)+9)) s‖ := by
    obtain ⟨ha,hb⟩ := inside hs
    simp only [weight,norm_cpow_eq_rpow_re_of_pos ha]
    apply Real.rpow_le_rpow_of_exponent_ge ha hb.le
    norm_num
    linarith
  have hw := wle (z := v) hs (by linarith)
  simp only [FirstWeight.scaled,norm_mul]
  apply (mul_le_mul_of_nonneg_right (FirstMoment.moment_bound hz.1 hz.2 hs)
    (norm_nonneg _)).trans
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) hw))
    (mul_le_of_le_one_right (norm_nonneg _) hw)

theorem bounded (hb : b < -9/2) (hc : 0 ≤ c) {V : ℂ → ℂ → ℂ}
    (hj : Continuous (fun x : Point => V x.2 x.1 - 1)) {S T : Set ℂ}
    (hs : IsCompact S) (ht : IsCompact T) (hi : S ⊆ strip b c)
    (hv : ∀ z ∈ S, ∀ w ∈ T, -(4*b+9) < (V w z).re + n) :
    ∃ C : ℝ, ∀ z ∈ S, ∀ w ∈ T, ‖numerator false n z (V w z)‖ ≤ C := by
  obtain ⟨m,hm,he⟩ := majorant hb hc
  let H (x : Point) := ((EdgeRec.next x.1)^[n+1] (profile false)).val
    (V x.2 x.1 - 1 + ((n+1:ℕ):ℂ))
  have hH : Family H := ExteriorTests.shifted hj (n+1)
  obtain ⟨D,hD⟩ := ((hs.prod ht).prod
    (isCompact_Icc (a := l false) (b := r false))).exists_bound_of_continuousOn hH.joint.continuousOn
  refine ⟨∫ s in I false, m s * D,?_⟩
  intro z hz w hw
  have hu := hv z hz w hw
  let v := V w z - 1 + ((n+1:ℕ):ℂ)
  have hh : -(4*b+9) < v.re := by
    simp only [v,add_re,sub_re,one_re,natCast_re]
    push_cast
    linarith
  change ‖∫ s in I false, Physical.original z s *
    (weight (sign false) v s * H (z,w) s)‖ ≤ _
  apply norm_integral_le_of_norm_le (hm.mul_const D)
  filter_upwards [EdgeWeak.ae false] with s hs'
  have h' := hD ((z,w),s) ⟨⟨hz,hw⟩,Ioo_subset_Icc_self hs'⟩
  rw [← mul_assoc,norm_mul]
  exact mul_le_mul (he z (hi hz) v hh s hs') h' (norm_nonneg _)
    ((norm_nonneg _).trans (he z (hi hz) v hh s hs'))

theorem bound (hb : b < -9/2) (hc : 0 ≤ c) {S T : Set ℂ}
    (hs : IsCompact S) (ht : IsCompact T) (hi : S ⊆ strip b c)
    (hv : ∀ z ∈ S, ∀ w ∈ T, -(4*b+9) < (move f k w z).re + n) :
    ∃ C : ℝ, ∀ z ∈ S, ∀ w ∈ T, ‖numerator false n z (move f k w z)‖ ≤ C :=
  bounded hb hc (joint f k) hs ht hi hv

end Cue.ExteriorEstimate
