import Cue.JetInnerIntegral

/-! Analytic continuation of the actual integrated inner kernel across
the pair pole. Only the leading coefficient at the origin is removed.
All other terms are integrated together and have zero residue. -/
noncomputable section
namespace Cue.JetInnerPair

open JetInnerControl JetInnerFrozen InnerFactor IContClear JetInnerIntegral
open Set Filter MeasureTheory IContCorner IContExpansion Cone Mellin Endpoint
open scoped Topology ContDiff

variable {K V : Set ℂ} {σ L : ℝ} {k w : ℂ} {b : Z} {g : Jets} {f : ℝ → ℂ}

def density (f : ℝ → ℂ) (σ : ℝ) (k w : ℂ) (b : Z) :=
  f b.1 * IContControl.weight k w b (∫ z, ConeMajorant.kernel InnerCutoff.cutoff
    k w σ b.1 b.2 (b.1*b.2) 1 z ∂halfPlane)

def original (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (L : ℝ) (w : ℂ) :=
  ∫ b in Outer.corner L, density f σ k w b

def continued (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (g : Jets) (m : ℕ) (L : ℝ) (w : ℂ) :=
  JetInnerFactor.productM f L k 0 (g 0 0) w + (rise m w)⁻¹ * integral f σ k m L w

theorem agreement (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hg : Ext σ k g) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ w : ℂ, 0 < w.re →
      IntegrableOn (term f σ k m w) (Outer.corner L) →
      IntegrableOn (density f σ k w) (Outer.corner L) ∧
      original f σ k L w = continued f σ k g m L w := by
  have ht := (IContGlobal.moving hs hk).1
  have ha := IContClear.agree (smooth k) (supported k) hs k m
  filter_upwards [self_mem_nhdsWithin,IContMeas.small (ht.and ha)] with L hl hL
  intro f hf w hw hi
  have hr := (IContDomain.positive hw m).2
  have hn := nonzero m hr
  have hp : 0 < w.re + m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨h₁,h₂⟩ := JetInnerFactor.integral hf hl hk hw 0 (g 0 0)
  have he : density f σ k w =ᵐ[volume.restrict (Outer.corner L)] fun b =>
      JetInnerFactor.separated f k 0 (g 0 0 w) w b + (rise m w)⁻¹ * term f σ k m w b := by
    filter_upwards [IContMeas.mem L] with b hb
    obtain ⟨hB,hq,hq'⟩ := hL b hb
    have h₃ := (hq b hB).2.2.2 w hw
    change (∫ z, ConeMajorant.kernel InnerCutoff.cutoff k w σ b.1 b.2 (b.1*b.2) 1 z
      ∂halfPlane) = IContActual.ac (kernel k) σ k (b.1*b.2) b w at h₃
    rw [density,h₃,term,err,(hq' b hB w hr).1,clear_eq hs hk hg m hp hr origin]
    unfold JetInnerFactor.separated IContControl.weight Outer.weighted
    field_simp
    ring
  have h₄ := hi.const_mul (rise m w)⁻¹
  refine ⟨(h₁.add h₄).congr he.symm,?_⟩
  rw [original,integral_congr_ae he,integral_add h₁ h₄,h₂,integral_const_mul]
  rfl

def value (f : ℝ → ℂ) (L : ℝ) (k : ℂ) (C : ℂ) :=
  C * ((∫ a in Ioo 0 L, (a:ℂ)^(2*k+4) * f a) * (Real.sqrt 2:ℂ))

theorem result (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hg : Ext σ k g) (hn : Nonresonant k) (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K)
    (hv : ∀ w ∈ K, 0 ≤ (w-w₂ k).re + 1/2) (hw : w₂ k ∈ V) :
    ∃ m : ℕ, ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      MeromorphicOn (continued f σ k g m L) V ∧
      (∀ w ∈ V, 0 < w.re → IntegrableOn (density f σ k w) (Outer.corner L) ∧
        original f σ k L w = continued f σ k g m L w) ∧
      HasResidue (continued f σ k g m L) (w₂ k) (value f L k (g 0 0 (w₂ k))) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1-(w₂ k).re)
  have hp : ∀ w ∈ K, 0 < w.re + m := by
    intro w hw'
    have e := hv w hw'
    rw [Complex.sub_re] at e
    linarith
  refine ⟨m,?_⟩
  filter_upwards [agreement hs hk hg m,integrate hs hk hg hK ho hi m hp hv,
    self_mem_nhdsWithin] with L hL ht' hl
  intro f hf
  have ht := ht' hf.continuous
  have ha := JetInnerResidue.mer hf hl (hg 0 0 origin).1 k 0
  have hd (w : ℂ) := (IContClear.diff m).analyticAt w
  refine ⟨fun w hw' => (ha w).add ((hd w).meromorphicAt.inv.mul
    (ht.2 w hw').meromorphicAt),fun w hw' h => hL hf w h (ht.1 w hw'),?_⟩
  have hr : regular (w₂ k) := fun n => (ResidueTerms.Den.taylor n).nonzero hn (.inl rfl)
  have hs' := zero_residue (((hd _).inv (nonzero m hr)).mul (ht.2 _ hw))
  have h := (JetInnerResidue.residue_B_integral hf hl (hg.hol hn (.inl rfl) 0 0 origin) hn hk).add hs'
  rw [add_zero] at h
  exact h

end Cue.JetInnerPair
