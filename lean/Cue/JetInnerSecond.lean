import Cue.JetInnerAverageFar
import Cue.JetInnerFinal

/-! Two angular powers and one radial power after dyadic cancellation. -/
noncomputable section
namespace Cue.JetInnerSecond

open JetInnerControl JetInnerAverageNear

open JetInnerNear JetInnerFrozen InnerFactor IContActual IContClear IContControl
open Set Filter MeasureTheory IContCorner IContExpansion
open scoped Topology ContDiff

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k w : ℂ} {b : Z} {g : Jets}

theorem estimate (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re)
    (hK : IsCompact K) (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ K, ∀ a v : ℝ, 0 ≤ a → a ≤ 1/48 → 0 ≤ v → v ≤ 2 →
      JetInnerDifference.Bound D (approx (fun j b => G H σ k m j b w)) a v := by
  have hc : IsCompact ((fun w : ℂ => w + m) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hp' : ∀ z ∈ (fun w : ℂ => w + m) '' K, 0 < z.re := by
    rintro _ ⟨w,hw,rfl⟩
    simpa using hp w hw
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn (diff m).continuous.continuousOn
  obtain ⟨C,hC,h₁⟩ := JetInnerAverageNear.estimate (gd (IContNear.good hH hs k) m) hc hp'
  obtain ⟨E,hE,h₂⟩ := JetInnerAverageFar.estimate (IContDecomp.smooth_far m hH) hs hk hc hp'
  refine ⟨C+max P 0*E,by positivity,?_⟩
  intro w hw a v ha ha' hv hv'
  have hc₁ := h₁ (w+m) (mem_image_of_mem _ hw) a v ha ha' hv hv'
  have hc₂ := h₂ (w+m) (mem_image_of_mem _ hw) a v ha ha' hv hv'
  have ht := JetInnerAverage.add (JetInnerAverage.mul hc₁
    (show ‖(-1:ℂ)^m‖ ≤ (1:ℝ) by simp))
    (JetInnerAverage.mul hc₂ ((hP w hw).trans (le_max_left _ 0)))
  rw [one_mul] at ht
  apply JetInnerAverage.congr ha ha' hv hv' ht
  intro b _
  unfold approx G B
  ring

theorem both_faces (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) (hb : b ∈ params) (hf : b.1 = 0 ∨ b.2 = 0) (hw : w ∈ V) :
    G (kernel k) σ k m 0 b w = G (kernel k) σ k m 0 0 w := by
  have h (x : Z) (hx : x ∈ params) := (coeff_analytic (smooth k) (supported k)
    hs hk hK ho hi m hp hx 0).continuousOn.continuousAt (ho.mem_nhds hw)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h _ hb).continuousWithinAt (s := {w}ᶜ)).tendsto
    ((h _ origin).continuousWithinAt (s := {w}ᶜ)).tendsto ?_
  filter_upwards [punctured w,eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hw)] with z hz hz'
  rw [clear_eq hs hk hg m (hp z (hi hz')) hz hb,
    clear_eq hs hk hg m (hp z (hi hz')) hz origin,hg.face _ hb hf hz]


theorem bound (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : Ext σ k g)
    (hK : IsCompact K) (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ b ∈ Outer.corner L, ∀ w ∈ V,
      ‖err σ k m w b‖ ≤ C*b.1*b.2 ∧
      ‖err σ k m w b - 2*err σ k m w (b.1,b.2/2)‖ ≤ C*b.1*b.2^2 := by
  obtain ⟨C,hC,hc⟩ := IContClear.uniform (smooth k) (supported k) hs hk hK m hp 2
  obtain ⟨D,hD,hd⟩ := estimate (smooth k) hs hk hK m hp
  refine ⟨D+3*C,by positivity,?_⟩
  filter_upwards [IContMeas.small hc] with L hL
  rintro ⟨a,v⟩ hx w hw
  have ha : 0 < a := hx.1.1
  have hv : 0 < v := hx.2.1
  have hv' : v ≤ 2 := hx.2.2.le
  have ha' : a ≤ 1/48 := (hL _ hx).1.1.2
  let T := approx (fun j b => G (kernel k) σ k m j b w)
  let R := fun y => JetInnerDifference.delta T a y
  let E := fun y => err σ k m w (a,y)
  have hE (y : ℝ) (hy : 0 < y) (hy' : y ≤ v) : ‖E y - R y‖ ≤ C*a*y^2 := by
    have hB : (a,y) ∈ Outer.corner L := ⟨hx.1,hy,hy'.trans_lt hx.2.2⟩
    obtain ⟨hb,hq⟩ := hL _ hB
    have h₁ := both_faces hs hk hg hK ho hi m hp
      (b := (0,y)) ⟨⟨by norm_num,by norm_num⟩,hy.le,hy'.trans hv'⟩ (.inl rfl) hw
    have h₂ := both_faces hs hk hg hK ho hi m hp
      (b := (a,0)) ⟨hb.1,le_rfl,by norm_num⟩ (.inr rfl) hw
    have ht := hq _ hb w (hi hw)
    have h₃ : G (kernel k) σ k m 0 (0,0) w = G (kernel k) σ k m 0 0 w := rfl
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
      pow_zero,one_mul,pow_one] at ht
    have he : E y - R y = F (kernel k) σ k m (a*y) (a,y) w - T (a,y) := by
      simp only [E,R,JetInnerDifference.delta,T,approx,err,h₁,h₂,h₃,mul_zero,zero_mul,
        Complex.ofReal_zero,add_zero,sub_self,sub_zero]
      ring
    rw [he]
    apply ht.trans
    change C*(a*y)^2 ≤ _
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show a^2 ≤ a by rw [pow_two]; exact mul_le_of_le_one_right ha.le (by linarith)) hC) (by positivity)
  obtain ⟨hA,hB⟩ := hd w (hi hw) a v ha.le ha' hv.le hv'
  have h₁ := hE v hv le_rfl
  have h₂ := hE (v/2) (half_pos hv) (half_le_self hv.le)
  change ‖R v‖ ≤ _ at hA
  change ‖R v - 2*R (v/2)‖ ≤ _ at hB
  change ‖E v‖ ≤ (D+3*C)*a*v ∧ ‖E v - 2*E (v/2)‖ ≤ (D+3*C)*a*v^2
  constructor
  · apply (norm_le_norm_sub_add _ (R v)).trans
    apply (add_le_add h₁ hA).trans
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC ha.le) hv.le)
      (show 0 ≤ 3-v by linarith)]
  rw [show E v - 2*E (v/2) =
      (E v - R v) - 2*(E (v/2)-R (v/2)) + (R v - 2*R (v/2)) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hB).trans
  rw [norm_mul,Complex.norm_two]
  apply (add_le_add_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))) _).trans
  nlinarith [mul_nonneg (mul_nonneg hC ha.le) (sq_nonneg v)]

end Cue.JetInnerSecond
