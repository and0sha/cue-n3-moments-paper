import Cue.JetInnerAverageNear

/-! Mixed estimates at the fixed interior singularity via the parameter
family of lifted amplitudes. -/
noncomputable section
namespace Cue.JetInnerAverageFar

open Set Filter MeasureTheory Mellin InnerFactor InnerExpansion JetInnerDifference
open JetInnerAverageNear InnerParameters
open scoped Topology ContDiff

variable {K : Set ℂ} {σ : ℝ} {k : ℂ} {H : Envelope}

theorem estimate (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hK : IsCompact K) (hp : ∀ w ∈ K, 0 < w.re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ K, ∀ a v : ℝ, 0 ≤ a → a ≤ 1/48 → 0 ≤ v → v ≤ 2 →
      Bound D (approx (fun j b => coefficient H σ k w b j)) a v := by
  let S := region ×ˢ circle
  have hs' : IsCompact S := by
    have he : Prod.snd '' box = S := by
      ext x
      refine ⟨?_,fun hx => ⟨(0,x),⟨JetInnerFrozen.origin,hx⟩,rfl⟩⟩
      rintro ⟨p,hp,rfl⟩
      exact hp.2
    rw [← he]
    exact compact_box.image continuous_snd
  let W : Weight := fun p => H p.2
  have hW : ContDiff ℝ ∞ W := hH.comp contDiff_snd
  let P := fun w : ℂ => (k,w)
  have hc : IsCompact (P '' K) := hK.image (continuous_const.prodMk continuous_id)
  let T : Z × ℂ × Z × Z → Ext := fun x => (0,P x.2.1,x.1,x.2.2)
  let J := fun (j : ℕ) x => (MixedTaylor.D ((1,0):Ext))^[j] (family W σ) (T x)
  let A := fun x : Z × ℂ × Z × Z => J 0 x + ((x.1.1*x.1.2:ℝ):ℂ)*J 1 x
  have hf : ∀ x ∈ params ×ˢ K ×ˢ S, ContDiffAt ℝ ∞ A x := by
    intro x hx
    have ht : ContDiff ℝ ∞ T := by unfold T P; fun_prop
    have hj (j : ℕ) : ContDiffAt ℝ ∞ (J j) x :=
      (InnerTaylor.iterAt (smooth hW σ (P x.2.1) (x.1,x.2.2) hx.2.2.2)
        ((1,0):Ext) j).comp x (f := T) ht.contDiffAt
    exact (hj 0).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_fst.fst.mul contDiffAt_fst.snd)).mul (hj 1))
  obtain ⟨C,hC,hb⟩ := JetInnerDifference.estimate (hK.prod hs') hf
  obtain ⟨g,ig,hg,ht⟩ := InnerMajorant.bound hs hc
    (by rintro _ ⟨w,hw,rfl⟩; exact ⟨hk,hp w hw⟩)
  have hn : 0 ≤ ∫ z, g z ∂halfPlane := integral_nonneg hg
  refine ⟨(∫ z, g z ∂halfPlane)*C,mul_nonneg hn hC,?_⟩
  intro w hw a v ha ha' hv hv'
  have hm := ht (P w) (mem_image_of_mem _ hw)
  have hi := InnerMajorant.localized ig hg hm
  let U := fun b z : Z => approx (fun j b => term H σ k w b j z) b
  have hu (b : Z) (_ : b ∈ params) :
      Integrable (U b) halfPlane ∧
      (∫ z, U b z ∂halfPlane) = approx (fun j b => coefficient H σ k w b j) b := by
    have h₀ := term_integrable hH hi b 0
    have h₁ := (term_integrable hH hi b 1).const_mul ((b.1*b.2:ℝ):ℂ)
    refine ⟨h₀.add h₁,?_⟩
    simp only [U,approx,coefficient,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one]
    change (∫ z, term H σ (P w).1 (P w).2 b 0 z + ((b.1*b.2:ℝ):ℂ) *
      term H σ (P w).1 (P w).2 b 1 z ∂halfPlane) = _
    rw [integral_add h₀ h₁,integral_const_mul]
  refine JetInnerAverage.congr ha ha' hv hv' (F := fun b => ∫ z, U b z ∂halfPlane)
    ?_ (fun b hb => (hu b hb).2)
  apply JetInnerAverage.integrate ha ha' hv hv' (fun b hb => (hu b hb).1) ig
  filter_upwards [hm,ConeMajorant.almost σ] with z hz hz'
  have hdir := on_circle (show 0 < radius σ z from Real.sqrt_pos.mpr hz'.2)
  by_cases hr : z ∈ region
  · have hf' := hb (w,z,dir σ z) ⟨hw,hr,hdir⟩ a v ha ha' hv hv'
    refine JetInnerAverage.congr ha ha' hv hv' (JetInnerAverage.mul hf' (hz hr)) ?_
    intro b hB
    have h₁ : pull σ b z ∈ box := ⟨hB,hr,hdir⟩
    have he (j : ℕ) : jet H σ k w j (pull σ b z) = J j (b,w,z,dir σ z) :=
      (slice_iter (p := (0,pull σ b z)) (s := P w)
        (smooth hW σ (P w) (pull σ b z) hdir) j).eq_of_nhds
    simp only [U,approx,term,indicator_of_mem h₁,he,A,P]
    ring
  have ho (b : Z) : pull σ b z ∉ box := fun h => hr h.2.1
  have hn' := hg z
  simp only [Bound,diff,delta,U,approx,term,indicator_of_notMem (ho _),zero_mul,mul_zero,
    sub_zero,add_zero,norm_zero]
  constructor <;> positivity

end Cue.JetInnerAverageFar
