import Cue.JetInnerDifference

/-! Passing mixed estimates through a fixed integrable kernel. -/
noncomputable section
namespace Cue.JetInnerAverage

open MeasureTheory InnerFactor JetInnerDifference

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {C D a v : ℝ} {z : ℂ} {F G : Z → ℂ}

theorem add (h : Bound C F a v) (h' : Bound D G a v) :
    Bound (C+D) (fun b => F b + G b) a v := by
  have he (v) : delta (fun b => F b + G b) a v = delta F a v + delta G a v := by
    unfold delta; ring
  have hd : diff (fun b => F b + G b) a v = diff F a v + diff G a v := by
    unfold diff; rw [he,he]; ring
  constructor
  · rw [he,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.1 h'.1)
  · rw [hd,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.2 h'.2)

theorem mul (h : Bound C F a v) (hz : ‖z‖ ≤ D) :
    Bound (D*C) (fun b => z * F b) a v := by
  have he (v) : delta (fun b => z * F b) a v = z * delta F a v := by unfold delta; ring
  have hd : diff (fun b => z * F b) a v = z * diff F a v := by unfold diff; rw [he,he]; ring
  constructor
  · rw [he,norm_mul,mul_assoc D,mul_assoc D]
    exact mul_le_mul hz h.1 (norm_nonneg _) ((norm_nonneg _).trans hz)
  · rw [hd,norm_mul,mul_assoc D,mul_assoc D]
    exact mul_le_mul hz h.2 (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem integrate {T : Z → α → ℂ} {g : α → ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/48) (hv : 0 ≤ v) (hv' : v ≤ 2)
    (hi : ∀ b ∈ params, Integrable (T b) μ)
    (ig : Integrable g μ)
    (he : ∀ᵐ x ∂μ, Bound (g x * C) (fun b => T b x) a v) :
    Bound ((∫ x, g x ∂μ)*C) (fun b => ∫ x, T b x ∂μ) a v := by
  let R := fun y x => delta (fun b => T b x) a y
  have he' (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) :
      Integrable (R y) μ ∧ delta (fun b => ∫ x, T b x ∂μ) a y = ∫ x, R y x ∂μ := by
    have i₁ := hi (a,y) ⟨⟨by dsimp; linarith,ha'⟩,hy,hy'⟩
    have i₂ := hi (0,y) ⟨⟨by norm_num,by norm_num⟩,hy,hy'⟩
    have i₃ := hi (a,0) ⟨⟨by dsimp; linarith,ha'⟩,le_rfl,by norm_num⟩
    have i₄ := hi (0,0) JetInnerFrozen.origin
    refine ⟨(i₁.sub i₂).sub (i₃.sub i₄),?_⟩
    unfold R delta
    dsimp only
    rw [← integral_sub i₁ i₂,← integral_sub i₃ i₄]
    exact (integral_sub (i₁.sub i₂) (i₃.sub i₄)).symm
  obtain ⟨i₁,h₁⟩ := he' v hv hv'
  obtain ⟨i₂,h₂⟩ := he' (v/2) (by positivity) (by linarith)
  constructor
  · rw [h₁,← integral_mul_const,← integral_mul_const,← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_ae i₁.norm (((ig.mul_const _).mul_const _).mul_const _)
      (he.mono fun _ h => h.1)
  · rw [diff,h₁,h₂,← integral_const_mul,← integral_sub i₁ (i₂.const_mul _),
      ← integral_mul_const,← integral_mul_const,← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_ae (i₁.sub (i₂.const_mul _)).norm
      (((ig.mul_const _).mul_const _).mul_const _) (he.mono fun _ h => h.2)

theorem congr (ha : 0 ≤ a) (ha' : a ≤ 1/48) (hv : 0 ≤ v) (hv' : v ≤ 2)
    (h : Bound C F a v) (he : ∀ b ∈ params, F b = G b) : Bound C G a v := by
  have hd (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) : delta F a y = delta G a y := by
    rw [delta,delta,he (a,y) ⟨⟨by dsimp; linarith,ha'⟩,hy,hy'⟩,
      he (0,y) ⟨⟨by norm_num,by norm_num⟩,hy,hy'⟩,
      he (a,0) ⟨⟨by dsimp; linarith,ha'⟩,le_rfl,by norm_num⟩,he (0,0) JetInnerFrozen.origin]
  unfold Bound diff at h
  rw [hd v hv hv',hd (v/2) (by positivity) (by linarith)] at h
  exact h

end Cue.JetInnerAverage
