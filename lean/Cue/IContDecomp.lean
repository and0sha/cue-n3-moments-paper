import Cue.IContExpansion

/-! # Recombining the regularized endpoint and the singular interior

Shifting w by m brings the endpoint and the recentered singular integral
simultaneously into their respective domains of absolute convergence.
The change on the interior is absorbed into a smooth multiplier.
-/
noncomputable section
namespace Cue.IContDecomp

open IContBase IContSplit IContActual IContNear IContExpansion InnerFactor
open MeasureTheory Set Filter Mellin
open scoped Topology ContDiff

def remove (m : ℕ) (y : ℝ) : ℂ := (1-cut y) / (y:ℂ)^m
def far (m : ℕ) (H : Envelope) (p : Y) := remove m p.2.2.1 * H p
def bare (H : Envelope) (σ : ℝ) (k : ℂ) (q : ℝ) (b : Z) (w : ℂ) :=
  ∫ z, raw H σ k w q b z ∂halfPlane

variable {H : Envelope} {σ : ℝ} {K : Set ℂ} {k : ℂ}

theorem smooth_remove (m : ℕ) : ContDiff ℝ ∞ (remove m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (show -(1/4:ℝ)<0 by norm_num) (by norm_num : (0:ℝ)<1/4)]
      with y hy
    simp only [remove,at_zero (abs_le.mpr hy),sub_self,zero_div]
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => (t:ℂ)^m) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.pow m)
  have hh : ContDiffAt ℝ ∞ (fun t => 1-cut t) y := contDiffAt_const.sub smooth_cut.contDiffAt
  have hn : (fun t : ℝ => (t:ℂ)^m) y ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy)
  have h' := hh.mul (h.inv hn)
  simpa only [remove,div_eq_mul_inv] using h'

theorem smooth_far (m : ℕ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (far m H) :=
  ((smooth_remove m).comp contDiff_snd.snd.fst).mul hH

theorem support_far (m : ℕ) (h : InnerExpansion.Supported H) :
    InnerExpansion.Supported (far m H) := by
  intro q b hb z hy hz
  exact h q b hb z hy (fun he => hz (by rw [far,he,mul_zero]))

theorem decompose (h : InnerExpansion.Supported H) (σ : ℝ) (k : ℂ) (q : ℝ) {b : Z}
    (hb : b ∈ params) (w : ℂ) (m : ℕ) :
    ac H σ k q b w =
      value (trunc H σ k) q b w + bare (far m H) σ k q b (w+m) := by
  rw [ac,AC,← away_eq (off h hb σ k q)]
  change value (trunc H σ k) q b w + _ = _
  congr 1
  unfold bare
  apply integral_congr_ae
  filter_upwards [ConeMajorant.almost σ] with z hz
  have hn := Complex.ofReal_ne_zero.mpr hz.1.ne'
  rw [← raw_eq,raw,raw,far,remove,show w+(m:ℂ)-1 = w-1+m by ring,
    Complex.cpow_add _ _ hn,Complex.cpow_natCast]
  field_simp

theorem original (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K)
    (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m) :
    Uniform K (fun q b w => bare H σ k q b (w+m))
      (fun j b w => InnerExpansion.coefficient H σ k (w+m) b j) := by
  let G : InnerParameters.Weight := fun p => H p.2
  let P := fun w : ℂ => (k,w+(m:ℂ))
  have hc : IsCompact (P '' K) := hK.image (continuous_const.prodMk
    (continuous_id.add continuous_const))
  have hd : P '' K ⊆ InnerMajorant.Domain := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hk,by simpa [P] using hp w hw⟩
  intro N
  obtain ⟨C,hC,hu⟩ := InnerUniform.absolute
    (show ContDiff ℝ ∞ G from hH.comp contDiff_snd) (fun _ _ => h) hs hc hd N
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with q hq
  exact fun b hb w hw => (hq (P w) (mem_image_of_mem _ hw) b hb).2.2.2

def expansion (H : Envelope) (σ : ℝ) (k : ℂ) (m j : ℕ) (b : Z) (w : ℂ) :=
  coeff m (trunc H σ k) j b w + InnerExpansion.coefficient (far m H) σ k (w+m) b j

/-- The O(q^N) bound persists past Re w=0, on every compact avoiding
the nonpositive integers. The number m of subtractions is arbitrary. -/
theorem uniform (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K)
    (hr : ∀ w ∈ K, IContExpansion.regular w) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) :
    Uniform K (ac H σ k) (expansion H σ k m) := by
  intro N
  obtain ⟨C,hC,h₁⟩ := uniform_subtracted (IContNear.good hH hs k) hK hr m hp N
  obtain ⟨B,hB,h₂⟩ := original (smooth_far m hH) (support_far m h) hs hk hK m hp N
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [h₁,h₂] with q hq hq'
  intro b hb w hw
  rw [decompose h σ k q hb w m,add_mul]
  simp only [expansion,mul_add,Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hq b hb w hw) (hq' b hb w hw))

end Cue.IContDecomp
