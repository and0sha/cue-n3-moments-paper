import Cue.JetInnerFactor

/-! Principal parts contributed by a separated scaled term. -/
noncomputable section
namespace Cue.JetInnerResidue

open Complex Set Filter MeasureTheory Cone Mellin Endpoint ResidueTerms
open JetInnerAngular JetInnerFactor
open scoped Topology ContDiff

variable {k p : ℂ} {j : ℕ} {L : ℝ} {f : ℝ → ℂ} {C : ℂ → ℂ}

theorem diffA (k : ℂ) (j : ℕ) : Differentiable ℂ (A k j) := by unfold A; fun_prop

theorem diffB (k : ℂ) (j : ℕ) : Differentiable ℂ (B k j) := by unfold B; fun_prop

theorem power (hl : 0 < L) : Differentiable ℂ (fun z : ℂ => (L:ℂ)^z) :=
  fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.mpr hl.ne'))

theorem mer (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hC : Meromorphic C) (k : ℂ) (j : ℕ) :
    Meromorphic (productM f L k j C) := by
  intro z
  have hr : Meromorphic (radialM f L) :=
    fun t => ((power hl).analyticAt t).meromorphicAt.mul (ac_meromorphic (smooth hf L) t)
  exact (hC z).mul (((angular_mer (B k j z)).comp_analyticAt
    ((diffB k j).analyticAt z)).mul ((hr (A k j z)).comp_analyticAt ((diffA k j).analyticAt z)))

theorem analytic_A (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hk : Nonresonant k) (hp : Face k p)
    (hx : j ≠ 0 ∨ p ≠ w₃ k) : AnalyticAt ℂ (fun w => radialM f L (A k j w)) p :=
  (((power hl).analyticAt _).mul (ac_regular (smooth hf L) (s := A k j p)
    (face_A hk hp hx))).comp (f := A k j) ((diffA k j).analyticAt p)

theorem analytic_B (hk : Nonresonant k) (hp : Face k p)
    (hx : j ≠ 0 ∨ p ≠ w₂ k) : AnalyticAt ℂ (fun w => angularM (B k j w)) p :=
  (angular_at (z := B k j p) (face_B hk hp hx)).comp ((diffB k j).analyticAt p)

theorem analytic (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hC : AnalyticAt ℂ C p)
    (hk : Nonresonant k) (hp : Face k p)
    (hx : j ≠ 0 ∨ p = w₄ k) : AnalyticAt ℂ (productM f L k j C) p := by
  obtain ⟨h₁,_,h₂⟩ := distinct hk
  exact hC.mul ((analytic_B hk hp (hx.imp_right (fun h => h.trans_ne h₂))).mul
    (analytic_A hf hl hk hp (hx.imp_right (fun h => h.trans_ne h₁))))

theorem residue_A (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hC : AnalyticAt ℂ C (w₃ k))
    (hk : Nonresonant k) : HasResidue (productM f L k 0 C) (w₃ k)
      (C (w₃ k) * (angularFactor k * (f 0 / 2))) := by
  have hb := analytic_B (j := 0) hk (.inr (.inl rfl)) (.inr (distinct hk).2.1.symm)
  have hp := ((power hl).analyticAt (A k 0 (w₃ k))).comp ((diffA k 0).analyticAt (w₃ k))
  have hr : HasResidue (fun w => ac (fun x => f (L*x)) (A k 0 w)) (w₃ k) (f 0 / 2) := by
    simpa [A] using Connection.radial (smooth hf L) (w₃ k)
  have h := Connection.mul_residue
    (Connection.mul_residue (Connection.mul_residue hr hp) hb) hC
  unfold productM radialM
  simpa only [Function.comp_def,B,Nat.cast_zero,add_zero,angular_value,
    show A k 0 (w₃ k) = 0 by simp [A],cpow_zero,one_mul] using h

theorem residue_B (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hC : AnalyticAt ℂ C (w₂ k))
    (hk : Nonresonant k) : HasResidue (productM f L k 0 C) (w₂ k)
      (C (w₂ k) * (radialM f L (2*k+5) * (Real.sqrt 2:ℂ))) := by
  have ha := analytic_A (j := 0) hf hl hk (.inl rfl) (.inr (distinct hk).2.1)
  have h := Connection.mul_residue (Connection.mul_residue (angular_res (w₂ k)) ha) hC
  have he : A k 0 (w₂ k) = 2*k+5 := by unfold A w₂ w₃; push_cast; ring
  rw [← he]
  refine Connection.congr_residue h ?_
  filter_upwards with w
  simp only [productM,B,Nat.cast_zero,add_zero]
  ring

theorem residue_B_integral (hf : ContDiff ℝ ∞ f) (hl : 0 < L)
    (hC : AnalyticAt ℂ C (w₂ k)) (hk : Nonresonant k) (hk' : -1 < k.re) :
    HasResidue (productM f L k 0 C) (w₂ k)
      (C (w₂ k) * ((∫ a in Ioo 0 L, (a:ℂ)^(2*k+4) * f a) * (Real.sqrt 2:ℂ))) := by
  have he := radial_integral (z := 2*k+5) hf hl (by norm_num; linarith)
  unfold ra at he
  rw [show 2*k+5-1=2*k+4 by ring] at he
  rw [he]
  exact residue_B hf hl hC hk

end Cue.JetInnerResidue
