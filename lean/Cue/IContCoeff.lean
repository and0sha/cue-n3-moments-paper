import Cue.IContJet

/-! # Continuation of all the individual moving-kernel coefficients in w

The recentering Jacobian and the stationary model are both included.
Only the endpoint y=0 is subtracted. The transverse singularity remains
Lebesgue integrable for the whole strict half-plane Re k > -1.
-/
noncomputable section
namespace Cue.IContCoeff

open InnerFactor InnerExpansion IContSplit IContJet MeasureTheory Set Filter Mellin
open scoped Topology ContDiff

variable {σ : ℝ} {k w : ℂ} {b : Z} {h : Space → ℂ}

def piece (σ : ℝ) (k : ℂ) (b : Z) (h : Space → ℂ) (n : ℕ) (w : ℂ) (z : Z) :=
  box.indicator (fun p => (MixedTaylor.D e)^[n] (twisted σ w h) (0,p)) (pull σ b z) *
    fixed σ k w z

def base (σ : ℝ) (k : ℂ) (b : Z) (h : Space → ℂ) (z : Z) :=
  box.indicator (fun p => h (0,p)) (pull σ b z) *
    fibre k (1+σ*z.1) z.2

def smoothPart (σ : ℝ) (k : ℂ) (b : Z) (h : Space → ℂ) (z : Z) :=
  h (0,pull σ b z) * fibre k (1+σ*z.1) z.2

theorem weight_eq (σ : ℝ) (k : ℂ) (b : Z) (h : Space → ℂ) (w : ℂ) :
    piece σ k b h 0 w = weight w (base σ k b h) := by
  funext z
  have he (p : E) : twisted σ w h (0,p) = h (0,p) := by simp [twisted,L,center_zero]
  simp only [piece,base,weight,fixed,scaledKernel,Function.iterate_zero_apply,he,one_mul,mul_left_comm]

theorem localized (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hw : 0 < w.re) :
    Integrable (region.indicator (fixed σ k w)) halfPlane := by
  have hd : ({(k,w)} : Set InnerMajorant.Param) ⊆ InnerMajorant.Domain :=
    singleton_subset_iff.mpr ⟨hk,hw⟩
  obtain ⟨g,hg,hn,hm⟩ := InnerMajorant.bound hs isCompact_singleton hd
  have he : ∀ᵐ z ∂halfPlane, z ∈ region → ‖fixed σ k w z‖ ≤ g z :=
    hm (k,w) (mem_singleton _)
  exact InnerMajorant.localized (σ := σ) (k := k) (w := w) hg hn he

theorem integrable (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (b : Z) (hh : Smooth h)
    (n : ℕ) (hw : 0 < w.re) : Integrable (piece σ k b h n w) halfPlane := by
  classical
  let g : E → ℂ := fun p => (MixedTaylor.D e)^[n] (twisted σ w h) (0,p)
  have hc : ContinuousOn g box := by
    intro p hp
    exact ((InnerTaylor.iterAt (hh.twist σ w p hp.2.2) _ n).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hm : Measurable (box.indicator g) :=
    hc.measurable_piecewise continuousOn_const compact_box.measurableSet
  obtain ⟨M,hM⟩ := compact_box.exists_bound_of_continuousOn hc
  have he : piece σ k b h n w = (fun z => box.indicator g (pull σ b z) *
      region.indicator (fixed σ k w) z) := by
    funext z
    by_cases hz : z ∈ region
    · rw [piece,indicator_of_mem hz]
    have hx : pull σ b z ∉ box := fun h => hz h.2.1
    simp [piece,indicator_of_notMem hx]
  rw [he]
  apply (localized hs hk hw).bdd_mul ((hm.comp (measurable_pull σ b)).aestronglyMeasurable)
    (c := max M 0)
  filter_upwards with z
  change ‖box.indicator _ _‖ ≤ _
  by_cases h : pull σ b z ∈ box
  · rw [indicator_of_mem h]
    exact (hM _ h).trans (le_max_left _ _)
  rw [indicator_of_notMem h,norm_zero]
  exact le_max_right _ _

theorem pos (hs : σ = 1 ∨ σ = -1) {z : Z} (hz : |z.1| ≤ 1/2) :
    0 < z.2^2 + (1+σ*z.1)^2 := by
  have h : 0 < 1+σ*z.1 := by
    rcases abs_le.mp hz with ⟨ha,hb⟩
    rcases hs with rfl|rfl <;> linarith
  positivity

theorem smooth_power {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Y} {f : Y → ℝ} (hf : ContDiffAt ℝ ∞ f p) (hp : 0 < f p) (k : ℂ) :
    ContDiffAt ℝ ∞ (fun y => (f y:ℂ)^k) p := by
  have hl : ContDiffAt ℂ ∞ Complex.log (f p : ℂ) :=
    Complex.contDiffAt_log (Complex.ofReal_mem_slitPlane.mpr hp)
  have hm := (hl.restrict_scalars ℝ).comp (f := fun x => (f x : ℂ)) p
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)
  apply ((hm.mul contDiffAt_const).cexp).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne hp.ne'] with x hx
  exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx) _

theorem near (hs : σ = 1 ∨ σ = -1) (k : ℂ) (b : Z) (hh : Smooth h) :
    IContBase.Near (smoothPart σ k b h) := by
  intro z hz _
  have hp := pos hs hz
  have hr : 0 < radius σ z := Real.sqrt_pos.mpr hp
  have hg : ContDiffAt ℝ ∞ (fun x : Z => x.2^2+(1+σ*x.1)^2) z := by fun_prop
  have hy : ContDiffAt ℝ ∞ (radius σ) z := hg.sqrt hp.ne'
  have hd : ContDiffAt ℝ ∞ (dir σ) z :=
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).div hy hr.ne').prodMk
      (contDiffAt_snd.div hy hr.ne')
  have hu : ContDiffAt ℝ ∞ (fun x => ((0,pull σ b x):Space)) z :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.prodMk hd))
  exact ((hh _ (on_circle hr)).comp z hu).mul (smooth_power hg hp k)

theorem extension (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hb : b ∈ params)
    (hh : Smooth h) (n : ℕ) :
    ∃ G, Extends (fun w => ∫ z, piece σ k b h n w z ∂halfPlane) G := by
  induction n generalizing h with
  | zero =>
    have ho : Off (base σ k b h) := by
      intro z _ hz
      have hx : pull σ b z ∉ box := fun hh => hz hh.2.1
      rw [base,indicator_of_notMem hx,zero_mul]
    have hm : Match (base σ k b h) (smoothPart σ k b h) := by
      intro z hz hy ht
      have hp := pos hs (z := z) (by rw [abs_of_pos hz]; exact hy)
      have hx : pull σ b z ∈ box := ⟨hb,⟨⟨hz.le,show z.1 ≤ 8 by linarith⟩,ht⟩,
        on_circle (Real.sqrt_pos.mpr hp)⟩
      rw [base,smoothPart,indicator_of_mem hx]
    have hi (w : ℂ) (hw : 0 < w.re) : Integrable (weight w (base σ k b h)) halfPlane :=
      (weight_eq σ k b h w) ▸ integrable hs hk b hh 0 hw
    simp_rw [weight_eq]
    exact ⟨_,extends_integral (near hs k b hh) ho hm hi⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih hh.d
    obtain ⟨G,hG⟩ := ih (hh.extra' σ)
    refine ⟨_,(hF.add (hG.mul (a := fun w => w) differentiable_id)).congr ?_⟩
    intro w hw
    dsimp only
    rw [← integral_const_mul,← integral_add (integrable hs hk b hh.d _ hw)
      ((integrable hs hk b (hh.extra' σ) _ hw).const_mul w)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : pull σ b z ∈ box
    · simp only [piece,indicator_of_mem hz,step hh hz.2.2]
      ring
    simp [piece,indicator_of_notMem hz]

/-- All coefficients of the scaled moving kernel extend to every w.
There are at most simple poles, on the nonpositive integers. -/
theorem coefficient_ac {H : Envelope} (hH : ContDiff ℝ ∞ H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hb : b ∈ params) (j : ℕ) :
    ∃ G, Extends (fun w => coefficient H σ k w b j) G := by
  obtain ⟨G,hG⟩ := extension hs hk hb
    (show Smooth (lift H σ k 0) from smooth_lift hH σ k 0) j
  refine ⟨_,(hG.mul (differentiable_const ((j.factorial:ℂ)⁻¹))).congr ?_⟩
  intro w _
  have he : term H σ k w b j = piece σ k b (lift H σ k 0) j w := by
    funext z
    have hj : jet H σ k w j = fun p => (MixedTaylor.D e)^[j]
        (twisted σ w (lift H σ k 0)) (0,p) := funext fun p => lifted H σ k w p j
    rw [piece,term,hj]
  simp only [coefficient,he,div_eq_mul_inv,mul_comm]

end Cue.IContCoeff
