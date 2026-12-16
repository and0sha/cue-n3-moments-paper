import Cue.JetInnerSolve

/-! The radial residue with the true moving inner kernel and the
complementary tail of the frozen model. The integrated difference,
including every higher jet, is regular at the radial face. -/
noncomputable section
namespace Cue.JetInnerTriple

open JetInnerDyadic JetInnerFrozen JetInnerControl JetInnerIntegral JetInnerRadial
open JetInnerPair JetInnerSolve IContCorner JetInnerFactor Cone Mellin Endpoint
open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {σ L : ℝ} {k w : ℂ} {f : ℝ → ℂ} {g : Jets} {i : Bool}

theorem matching (hk : -1 < k.re) (hg : Ext (InnerPartition.sign i) k g) (hl : 0 < L)
    (hf : ContDiff ℝ ∞ f) (hp : 0 < w.re) (ht : w.re < -2*k.re-1)
    (he : original f (InnerPartition.sign i) k L w =
      continued f (InnerPartition.sign i) k g 4 L w)
    (hi : IntegrableOn (term f (InnerPartition.sign i) k 4 w) (Outer.corner L))
    (hb : ∀ s, IntegrableOn (part s f (InnerPartition.sign i) k 4 w) (Outer.corner L)) :
    JetInnerMatched.input f i k L w =
      matched f L i k g w + JetInnerSolve.residual f (InnerPartition.sign i) k L w := by
  unfold JetInnerMatched.input JetInnerMatched.outer
  rw [he,(tail_integral hg hk hp ht).2,(JetInnerFactor.integral hf hl hk hp 0 (tailM i k g)).2]
  unfold continued matched JetInnerSolve.residual
  rw [JetInnerSolve.identity hi hb,mul_div_cancel_left₀ _ (factor_ne hk hp)]
  ring

theorem radial (i : Bool) (hk : -1 < k.re) (ht : k.re < -1/2) (hn : Nonresonant k) :
    ∃ (V : Set ℂ) (z : ℂ), IsOpen V ∧ IsPreconnected V ∧ w₃ k ∈ V ∧ z ∈ V ∧
      0 < z.re ∧ z.re < -2*k.re-1 ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → f 0 = 1 →
        ∃ F, MeromorphicOn F V ∧ JetInnerMatched.input f i k L =ᶠ[𝓝 z] F ∧
          HasResidue (JetInnerFinal.contribution k F) (w₃ k)
            (radialFactor k * Models.J i (w₃ k) k) := by
  let σ := InnerPartition.sign i
  have hs : σ = 1 ∨ σ = -1 := JetInnerMatched.sign i
  obtain ⟨V,z,ho,hc,hw,hz,h₁,h₂,hV⟩ := JetInnerRadial.window hs hk ht hn
  obtain ⟨g,hg,_,_⟩ := IContResult.moving hs hk
  have he : Ext (InnerPartition.sign i) k g := hg
  let r := z.re/2
  have hr : 0 < r := half_pos h₁
  have hp : ∀ w ∈ Metric.closedBall z r, 0 < w.re := by
    intro w h
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    have h' := (neg_le_abs (w-z).re).trans ((Complex.abs_re_le_norm _).trans h)
    rw [Complex.sub_re] at h'
    unfold r at h'
    linarith
  have ha := JetInnerIntegral.integrate hs hk hg (isCompact_closedBall z r)
    Metric.isOpen_ball Metric.ball_subset_closedBall 4
    (fun w h => by norm_num; linarith [hp w h])
    (fun w h => by norm_num [w₂]; linarith [hp w h])
  refine ⟨V,z,ho,hc,hw,hz,h₁,h₂,?_⟩
  filter_upwards [hV,ha,JetInnerPair.agreement hs hk hg 4,self_mem_nhdsWithin]
    with L hL hI hE hl
  intro f hf h₀
  have hb := hL hf.continuous
  obtain ⟨hm,hR⟩ := JetInnerSolve.regular hk hn hw (fun s => (hb s).2.1)
  have hfz : Meromorphic (matched f L i k g) := by
    rw [match_eq]
    exact JetInnerResidue.mer hf hl (Models.along_curve i (show (0:ℝ) < 6 by norm_num)
      (x := fun _ => k) (y := id) (by fun_prop) (by fun_prop)) k 0
  refine ⟨fun w => matched f L i k g w + JetInnerSolve.residual f σ k L w,
    fun w h => (hfz w).add (hm w h),?_,?_⟩
  · filter_upwards [ho.mem_nhds hz,Metric.ball_mem_nhds z hr,
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h₂)] with w hv h h'
    have hI' := (hI hf.continuous).1 w h
    have hw' := hp w (Metric.ball_subset_closedBall h)
    exact matching hk he hl hf hw' h' (hE hf w hw' hI').2 hI' (fun s => (hb s).1 w hv)
  have hh := Connection.mul_residue
    (((matched_residues hf hl hn hk i g).2.1).add hR) (JetInnerFinal.regular k (w₃ k))
  rw [← Models.radial_eq]
  convert hh using 1
  unfold Models.radial
  rw [h₀]
  ring

end Cue.JetInnerTriple
