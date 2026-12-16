import Cue.JetInnerResidue

/-! Freeze the actual continued jets of the moving kernel at the origin.
Both faces of the leading jet agree with this same germ. On the
convergence strip its missing tail is the ordinary complementary integral.
The resulting meromorphic continuation recovers the full model. -/
noncomputable section
namespace Cue.JetInnerFrozen

open Complex Set Filter MeasureTheory Cone Mellin Endpoint ResidueTerms
open InnerFactor IContCorner JetInnerFactor JetInnerResidue
open scoped Topology ContDiff

variable {σ L : ℝ} {k p w : ℂ} {f : ℝ → ℂ} {g : Jets} {i : Bool}

def Ext (σ : ℝ) (k : ℂ) (g : Jets) :=
  ∀ j b, b ∈ params → IContSplit.Extends
    (fun w => InnerAnalytic.coeff InnerCutoff.bare σ b j (k,w)) (g j b)

theorem origin : (0:Z) ∈ params := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> norm_num

theorem Ext.hol (hg : Ext σ k g) (hk : Nonresonant k) (hp : Face k p)
    (j : ℕ) (b : Z) (hb : b ∈ params) : AnalyticAt ℂ (g j b) p :=
  (hg j b hb).2.1 _ fun n => (Den.taylor n).nonzero hk hp

theorem Ext.frozen (hg : Ext σ k g) (b : Z) (hb : b ∈ params)
    (hf : b.1 = 0 ∨ b.2 = 0) (p : ℂ) : g 0 b =ᶠ[𝓝[≠] p] g 0 0 := by
  apply Connection.continue_eq (a := 1) (hg 0 b hb).1 (hg 0 0 origin).1 _ p
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < (1:ℂ).re by norm_num))] with w hw
  rw [← (hg 0 b hb).2.2.2 w hw,← (hg 0 0 origin).2.2.2 w hw]
  dsimp only
  rw [InnerCutoff.leading hb hf,InnerCutoff.leading origin (.inl rfl)]

theorem Ext.face (hg : Ext σ k g) (b : Z) (hb : b ∈ params)
    (hf : b.1 = 0 ∨ b.2 = 0) (hw : IContExpansion.regular w) :
    g 0 b w = g 0 0 w := by
  have h₁ := (hg 0 b hb).2.1 w hw
  have h₂ := (hg 0 0 origin).2.1 w hw
  exact tendsto_nhds_unique_of_eventuallyEq
    (h₁.continuousAt.continuousWithinAt (s := {w}ᶜ)).tendsto
    (h₂.continuousAt.continuousWithinAt (s := {w}ᶜ)).tendsto
    (hg.frozen b hb hf w)

theorem model_analytic (i : Bool) (hk : Nonresonant k) (hp : Face k p) :
    AnalyticAt ℂ (Models.continued i 6 k) p := by
  apply analyticAt_const.mul
  cases i
  · exact (Faces.regular hk p hp).1
  · exact (Faces.regular hk p hp).2

def tailM (i : Bool) (k : ℂ) (g : Jets) (w : ℂ) :=
  Models.continued i 6 k w - g 0 0 w

theorem tail_mer (hg : Ext (InnerPartition.sign i) k g) : Meromorphic (tailM i k g) := by
  have hm : Meromorphic (Models.continued i 6 k) :=
    Models.along_curve i (show (0:ℝ) < 6 by norm_num)
      (x := fun _ => k) (y := id) (by fun_prop) (by fun_prop)
  exact fun w => (hm w).sub ((hg 0 0 origin).1 w)

theorem tail_hol (hg : Ext (InnerPartition.sign i) k g) (hk : Nonresonant k) (hp : Face k p) :
    AnalyticAt ℂ (tailM i k g) p :=
  (model_analytic i hk hp).sub (hg.hol hk hp 0 0 origin)

theorem tail_integral (hg : Ext (InnerPartition.sign i) k g) (hk : -1 < k.re)
    (hw : 0 < w.re) (ht : w.re < -2*k.re-1) :
    Integrable (InnerPartition.tail i k w) halfPlane ∧
      (∫ z, InnerPartition.tail i k w z ∂halfPlane) = tailM i k g w := by
  obtain ⟨h,h'⟩ := InnerPartition.matching i hk hw ht origin (.inl rfl)
  have e := (hg 0 0 origin).2.2.2 w hw
  dsimp only at e
  rw [e,add_comm] at h'
  exact ⟨h,eq_sub_of_add_eq h'⟩

def matched (f : ℝ → ℂ) (L : ℝ) (i : Bool) (k : ℂ) (g : Jets) (w : ℂ) :=
  productM f L k 0 (g 0 0) w + productM f L k 0 (tailM i k g) w

theorem match_eq (f : ℝ → ℂ) (L : ℝ) (i : Bool) (k : ℂ) (g : Jets) :
    matched f L i k g = productM f L k 0 (Models.continued i 6 k) := by
  funext w
  unfold matched productM tailM
  ring

theorem matched_residues (hf : ContDiff ℝ ∞ f) (hl : 0 < L)
    (hk : Nonresonant k) (hk' : -1 < k.re) (i : Bool) (g : Jets) :
    HasResidue (matched f L i k g) (w₄ k) 0 ∧
    HasResidue (matched f L i k g) (w₃ k)
      (Models.continued i 6 k (w₃ k) * (angularFactor k * (f 0 / 2))) ∧
    HasResidue (matched f L i k g) (w₂ k)
      (Models.continued i 6 k (w₂ k) * ((∫ a in Ioo 0 L, (a:ℂ)^(2*k+4) * f a) *
        (Real.sqrt 2:ℂ))) := by
  rw [match_eq]
  exact ⟨zero_residue (analytic hf hl (model_analytic i hk (.inr (.inr rfl)))
      hk (.inr (.inr rfl)) (.inr rfl)),
    residue_A hf hl (model_analytic i hk (.inr (.inl rfl))) hk,
    residue_B_integral hf hl (model_analytic i hk (.inl rfl)) hk hk'⟩

theorem Ext.higher (hg : Ext σ k g) (hf : ContDiff ℝ ∞ f) (hl : 0 < L)
    (hk : Nonresonant k) (hp : Face k p) (j : ℕ) :
    HasResidue (productM f L k (j+1) (g (j+1) 0)) p 0 :=
  zero_residue (analytic hf hl (hg.hol hk hp _ _ origin) hk hp (.inl (Nat.succ_ne_zero _)))

end Cue.JetInnerFrozen
